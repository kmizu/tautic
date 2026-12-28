"""Write docs/version.json, the version that the documentation site shows.

The version comes from rust/cli/Cargo.toml, so a release needs no change to the site.
"""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def project_version(manifest: str) -> str:
    match = re.search(r'^version = "([^"]+)"', manifest, re.MULTILINE)
    if not match:
        raise SystemExit("rust/cli/Cargo.toml does not set a version")
    return match.group(1)


def main() -> None:
    version = project_version((ROOT / "rust/cli/Cargo.toml").read_text(encoding="utf-8"))
    (ROOT / "docs/version.json").write_text(json.dumps({"version": version}) + "\n", encoding="utf-8")
    print(f"docs/version.json: {version}")


if __name__ == "__main__":
    main()
