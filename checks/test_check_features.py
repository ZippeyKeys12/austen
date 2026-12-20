import check_features
from check_features import Configuration


def metadata(**packages: dict[str, list[str]]) -> dict:
    return {"packages": [{"name": name, "features": features} for name, features in packages.items()]}


def test_each_package_is_selected_bare_and_once_per_feature():
    selected = check_features.configurations(
        metadata(cli={"default": [], "smt": ["lib/smt"], "bennet": ["dep:bennet"]}, bennet={})
    )
    assert selected == [
        Configuration("bennet", None),
        Configuration("cli", None),
        Configuration("cli", "bennet"),
        Configuration("cli", "smt"),
    ]
    assert selected[2].cargo(("--all-targets",)) == [
        *("cargo", "clippy", "--locked", "-p", "cli", "--no-default-features"),
        *("--features", "bennet", "--all-targets"),
    ]
    assert selected[0].cargo(()) == ["cargo", "clippy", "--locked", "-p", "bennet", "--no-default-features"]


def test_features_that_provision_a_tool_are_selected_only_on_request():
    packages = metadata(
        cli={
            "aflpp": ["dep:aflpp"],
            "aflpp-vendored": ["aflpp", "aflpp/vendored"],
            "everything": ["aflpp", "tools"],
            "tools": ["aflpp/vendored"],
        },
        aflpp={"vendored": []},
    )
    routine = check_features.configurations(packages)
    assert [configuration.label for configuration in routine] == [
        "aflpp [no features]",
        "cli [no features]",
        "cli [aflpp]",
    ]
    provisioning = check_features.configurations(packages, provisioning=True)
    assert {configuration.label for configuration in provisioning} - {
        configuration.label for configuration in routine
    } == {
        "aflpp [vendored]",
        "cli [aflpp-vendored]",
        "cli [everything]",
        "cli [tools]",
    }


def test_provisioning_through_renamed_workspace_dependency():
    packages = metadata(cli={"tools": ["adapter?/native"]}, backend={"native": ["vendored"], "vendored": []})
    packages["packages"][0]["dependencies"] = [{"name": "backend", "rename": "adapter"}]
    assert Configuration("cli", "tools") not in check_features.configurations(packages)
    assert Configuration("cli", "tools") in check_features.configurations(packages, provisioning=True)
