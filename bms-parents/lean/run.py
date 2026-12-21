"""Convert JSON lines with the verified Lean parent-table normalizer."""
import argparse
from pathlib import Path
import subprocess

import verify


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default=verify.levels.executable())
    cli.add_argument("--base", type=Path, default=verify.OUTPUT)
    cli.add_argument("--levels", type=Path, default=verify.ORDINARY)
    args = cli.parse_args()
    if not (args.base / "ParenVerified.olean").is_file():
        raise SystemExit("Missing ParenVerified.olean. Run python verify.py first.")
    if not (args.levels / "BMVerified.olean").is_file():
        raise SystemExit("Missing BMVerified.olean. Check --levels or run python verify.py first.")
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    driver = verify.HERE.parent / "tests/CheckMarkedHtml.lean"
    env = verify.environment(args.base, args.levels)
    result = subprocess.run([lean, "-j", "1", "-M", "4200", "-DwarningAsError=true",
                             "--run", str(driver)], cwd=verify.HERE, env=env)
    raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
