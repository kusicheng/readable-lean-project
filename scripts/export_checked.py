"""Export a checked Lean file after Lake has resolved the project environment."""

import argparse
import os
from pathlib import Path
import subprocess
import sys


ADAPTER = Path(__file__).resolve().parents[1] / "Adapter.lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", help="JSON output path, or - for standard output")
    parser.add_argument("source", help="Lean file or comma-separated module names")
    parser.add_argument("names", nargs="*", help="Optional declaration names")
    parser.add_argument("--lake", default="lake", help="Lake executable")
    args = parser.parse_args()

    try:
        # Lean 4.19's lake env prints the settings Lake would give its child.
        # Resolve them before starting the Lean worker.
        settings = subprocess.check_output([args.lake, "env"], encoding="utf-8")
        environment = os.environ.copy()
        for line in settings.splitlines():
            name, separator, value = line.partition("=")
            if not separator or not name.isidentifier():
                raise ValueError("Unexpected setting from lake env")
            if value:
                environment[name] = value
            else:
                environment.pop(name, None)
        lean = environment.get("LEAN")
        if not lean:
            raise ValueError("Lake did not identify the Lean executable")
        return subprocess.call([lean, "--run", str(ADAPTER), args.output, args.source, *args.names],
                               env=environment)
    except subprocess.CalledProcessError as error:
        return error.returncode
    except (OSError, ValueError) as error:
        print(f"Lean export failed. {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
