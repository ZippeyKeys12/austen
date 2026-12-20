"""Lint every workspace package under each of its Cargo features alone.

The all-engine build does not exercise code compiled only when a feature
is absent. Check each configuration first over libraries and binaries,
then over all targets.

The configurations come from `cargo metadata`, so a feature added to a
manifest is covered without editing this file. Features that provision a
native tool (`vendored`, `*-vendored`, and anything enabling one) download and
build that tool from the build script, under Clippy too. They are left out
unless `--provisioning` asks for them.
"""

import json
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

import typer

ROOT = Path(__file__).resolve().parents[1]

#: The two target selections each configuration is linted under. Without
#: `--all-targets` Cargo leaves dev-dependencies out of feature resolution,
#: which is the only way to see `austen-lib` without the features its own
#: tests enable through a self dev-dependency.
TARGET_SELECTIONS = ((), ("--all-targets",))


@dataclass(frozen=True)
class Configuration:
    package: str
    #: One enabled feature, or `None` for the build with no features.
    feature: Optional[str]

    @property
    def label(self) -> str:
        return f"{self.package} [{self.feature or 'no features'}]"

    def cargo(self, selection: tuple[str, ...]) -> list[str]:
        features = ["--features", self.feature] if self.feature else []
        return ["cargo", "clippy", "--locked", "-p", self.package, "--no-default-features", *features, *selection]


def provisions_a_tool(start: tuple[str, str], edges: dict[tuple[str, str], list[tuple[str, str]]]) -> bool:
    """Follow declared feature forwarding, including renamed workspace dependencies."""
    pending = [start]
    seen = set()
    while pending:
        node = pending.pop()
        if node in seen:
            continue
        seen.add(node)
        if node[1] == "vendored" or node[1].endswith("-vendored"):
            return True
        pending.extend(edges.get(node, ()))
    return False


def configurations(metadata: dict, *, provisioning: bool = False) -> list[Configuration]:
    """Every workspace package with no features, then with each feature alone."""
    edges = {}
    for package in metadata["packages"]:
        name = package["name"]
        aliases = {dep["rename"] or dep["name"]: dep["name"] for dep in package.get("dependencies", ())}
        for feature, entries in package["features"].items():
            targets = []
            for entry in entries:
                if "/" in entry:
                    alias, child = entry.split("/", 1)
                    alias = alias.removesuffix("?")
                    targets.append((aliases.get(alias, alias), child))
                elif not entry.startswith("dep:"):
                    targets.append((name, entry))
            edges[name, feature] = targets

    selected = []
    for package in sorted(metadata["packages"], key=lambda package: package["name"]):
        features = package["features"]
        selected.append(Configuration(package["name"], None))
        for feature in sorted(features):
            if feature != "default" and (provisioning or not provisions_a_tool((package["name"], feature), edges)):
                selected.append(Configuration(package["name"], feature))
    return selected


app = typer.Typer(add_completion=False, help=__doc__)


@app.command()
def main(
    packages: Optional[list[str]] = typer.Option(None, "--package", "-p", help="lint only this package (repeatable)"),
    provisioning: bool = typer.Option(
        False, "--provisioning", help="include features that download and build native tools"
    ),
    allowed: Optional[list[str]] = typer.Option(None, "--allow", "-A", help="allow this Clippy lint (repeatable)"),
    list_only: bool = typer.Option(False, "--list", help="print the configurations and exit"),
) -> None:
    metadata = subprocess.check_output(["cargo", "metadata", "--locked", "--no-deps", "--format-version=1"], cwd=ROOT)
    selected = configurations(json.loads(metadata), provisioning=provisioning)
    if packages:
        unknown = sorted(set(packages) - {configuration.package for configuration in selected})
        if unknown:
            typer.echo(f"no workspace package named {', '.join(unknown)}", err=True)
            raise typer.Exit(2)
        selected = [configuration for configuration in selected if configuration.package in packages]
    if list_only:
        for configuration in selected:
            typer.echo(configuration.label)
        return

    lint_flags = ["-D", "warnings", *(flag for lint in allowed or () for flag in ("-A", lint))]
    failed = []
    for configuration in selected:
        for selection in TARGET_SELECTIONS:
            command = [*configuration.cargo(selection), "--", *lint_flags]
            typer.echo(f"==> {' '.join(command)}", err=True)
            if subprocess.run(command, cwd=ROOT).returncode != 0:
                failed.append(" ".join(command))
    if failed:
        typer.echo(f"{len(failed)} of {len(selected) * len(TARGET_SELECTIONS)} feature checks failed:", err=True)
        for command in failed:
            typer.echo(f"  {command}", err=True)
        raise typer.Exit(1)
    typer.echo(f"{len(selected)} feature configurations are clean under both target selections.", err=True)


if __name__ == "__main__":
    app()
