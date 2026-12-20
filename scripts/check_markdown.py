"""Check local links, images and heading anchors in the Austen source tree."""

import os
import re
import subprocess
import tomllib
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple
from urllib.parse import unquote, urlsplit

import typer
from markdown_it import MarkdownIt
from markdown_it.parser_inline import RuleFuncInlineType
from markdown_it.rules_inline import StateInline, image, link
from markdown_it.token import Token


def track_link(rule: RuleFuncInlineType, kind: str) -> RuleFuncInlineType:
    """Keep the source span of each Markdown link for line-numbered diagnostics."""

    def parse(state: StateInline, silent: bool) -> bool:
        start, first_token = state.pos, len(state.tokens)
        if not rule(state, silent):
            return False
        if not silent:
            token = next(token for token in state.tokens[first_token:] if token.type == kind)
            token.meta["source_span"] = (start, state.pos)
        return True

    return parse


MARKDOWN = MarkdownIt(options_update={"inline_definitions": True, "store_labels": True})
MARKDOWN.inline.ruler.at("link", track_link(link, "link_open"))
MARKDOWN.inline.ruler.at("image", track_link(image, "image"))


def link_destination(token: Token) -> str | None:
    """The destination of a link or image token, or None for any other token."""
    if token.type == "link_open":
        return str(token.attrs["href"])
    if token.type == "image":
        return str(token.attrs["src"])
    return None


def markdown_link_lines(text: str) -> Iterator[tuple[int, str]]:
    """Yield inline destinations at their use sites and reference destinations at their definitions."""
    for token in MARKDOWN.parse(text):
        if token.map is None:
            continue
        if token.type == "definition":
            yield token.map[0] + 1, token.meta["url"]
        elif token.type == "inline":
            for child in token.children or ():
                if "label" in child.meta or (destination := link_destination(child)) is None:
                    continue
                start, _ = child.meta.get("source_span", (0, 0))
                yield token.map[0] + 1 + token.content.count("\n", 0, start), destination


def markdown_anchors(text: str) -> set[str]:
    anchors = set()
    suffixes: dict[str, int] = {}
    tokens = MARKDOWN.parse(text)
    for token, inline in zip(tokens, tokens[1:]):
        if token.type != "heading_open":
            continue
        heading = "".join(
            " " if child.type == "softbreak" else child.content
            for child in inline.children or ()
            if child.type in {"text", "code_inline", "softbreak"}
        ).lower()
        base = re.sub(r"[^\w\- ]", "", heading).replace(" ", "-")
        anchor = base
        suffix = suffixes.get(base, 0)
        while anchor in anchors:
            suffix += 1
            anchor = f"{base}-{suffix}"
        suffixes[base] = suffix
        anchors.add(anchor)
    return anchors


def has_anchor(document: Path, fragment: str, cache: dict[Path, set[str]]) -> bool:
    """Whether a Markdown file defines a heading anchor, caching each file's anchors."""
    if document not in cache:
        cache[document] = markdown_anchors(document.read_text(encoding="utf-8"))
    return unquote(fragment) in cache[document]


class BrokenLink(NamedTuple):
    """A local link that does not resolve; `anchor` when only its heading is missing."""

    line: int
    href: str
    anchor: bool


def broken_links(
    document: Path,
    root: Path,
    anchors: dict[Path, set[str]],
    repository: str | None = None,
    *,
    available: set[Path] | None = None,
) -> Iterator[BrokenLink]:
    """Yield a Markdown file's local links that do not resolve inside `root`.

    A target must exist under `root`, and a fragment on a Markdown target must
    name one of its headings. Other URLs are not followed, except `blob` and
    `tree` links below `repository`, the URL path of the GitHub repository
    that `root` is published as.
    """
    for line, href in markdown_link_lines(document.read_text(encoding="utf-8")):
        link = urlsplit(href)
        relative = unquote(link.path)
        if link.scheme or link.netloc:
            if link.netloc != "github.com" or repository is None or not relative.startswith(repository):
                continue
            tail = relative.removeprefix(repository).split("/", 2)
            if len(tail) != 3 or tail[0] not in {"blob", "tree"}:
                continue
            target = root / tail[2]
        elif relative.startswith("/"):
            target = root / relative.lstrip("/")
        else:
            target = document.parent / relative if relative else document
        target = target.resolve()
        if (
            not target.is_relative_to(root)
            or not target.exists()
            or (available is not None and target not in available)
        ):
            yield BrokenLink(line, href, anchor=False)
        elif link.fragment and target.is_file() and target.suffix == ".md":
            if not has_anchor(target, link.fragment, anchors):
                yield BrokenLink(line, href, anchor=True)


def _repository_path(source: Path) -> str | None:
    """The path of the public repository's GitHub URL, from the workspace manifest."""
    manifest = source / "Cargo.toml"
    if not manifest.is_file():
        return None
    url = tomllib.loads(manifest.read_text()).get("workspace", {}).get("package", {}).get("repository")
    return urlsplit(url).path.rstrip("/") + "/" if url else None


def tracked_files(root: Path) -> set[Path]:
    """The files under the checkout `root` that Git tracks or would add."""
    paths = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=root)
    return {root / name for name in os.fsdecode(paths).split("\0") if name}


def with_directories(files: set[Path], root: Path) -> set[Path]:
    """`files` and each directory between one of them and `root`, the link targets that count as present."""
    available = files | {root}
    for file in files:
        for parent in file.parents:
            # A directory already present has brought its own parents with it.
            if parent in available:
                break
            available.add(parent)
    return available


def validate_readmes(source: Path, *, available: set[Path] | None = None) -> None:
    repository = _repository_path(source)
    root = source.resolve()
    anchors: dict[Path, set[str]] = {}
    readmes = source.rglob("*.md") if available is None else sorted(p for p in available if p.suffix == ".md")
    for readme in readmes:
        if not readme.is_file():
            continue
        for broken in broken_links(readme, root, anchors, repository, available=available):
            problem = "missing README anchor" if broken.anchor else "link points outside the public tree"
            raise ValueError(f"{readme.relative_to(source)}: {problem}: {broken.href}")


def main(root: Path = Path(".")) -> None:
    """Check this checkout or an unpacked source tree."""
    root = root.resolve()
    if not (root / "Cargo.toml").is_file():
        raise typer.BadParameter(f"no workspace manifest under {root}")
    if (root / ".git").exists():
        files = tracked_files(root)
    else:
        # An unpacked export has no Git index. Ignore build and tool output.
        files = set()
        for directory, dirs, names in root.walk():
            dirs[:] = [name for name in dirs if name != "target" and (name == ".github" or not name.startswith("."))]
            files.update(directory / name for name in names)
    try:
        validate_readmes(root, available=with_directories(files, root))
    except ValueError as error:
        typer.echo(str(error), err=True)
        raise typer.Exit(1) from error


if __name__ == "__main__":
    typer.run(main)
