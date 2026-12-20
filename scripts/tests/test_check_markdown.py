"""Local links and anchors in an exported source tree."""

import pytest

from check_markdown import validate_readmes


@pytest.mark.parametrize(
    "link",
    ["docs/dev/README.md", "README.md#missing", "https://github.com/ZippeyKeys12/austen/blob/master/docs/usage.md"],
)
def test_readme_links_cannot_reference_removed_files_or_anchors(tmp_path, link):
    (tmp_path / "Cargo.toml").write_text('[workspace.package]\nrepository = "https://github.com/ZippeyKeys12/austen"\n')
    (tmp_path / "README.md").write_text(f"# Austen\n\n[Guide]({link})\n")
    with pytest.raises(ValueError):
        validate_readmes(tmp_path)


def test_readme_links_can_use_an_angle_bracketed_destination(tmp_path):
    (tmp_path / "Developer Guide.md").write_text("# Getting started\n")
    (tmp_path / "README.md").write_text('# Austen\n\n[Guide](<Developer Guide.md#getting-started> "Start here")\n')

    validate_readmes(tmp_path)


def test_readme_images_must_be_present_in_the_public_tree(tmp_path):
    (tmp_path / "README.md").write_text("# Austen\n\n![Architecture](architecture.png)\n")

    with pytest.raises(ValueError, match="architecture[.]png"):
        validate_readmes(tmp_path)
