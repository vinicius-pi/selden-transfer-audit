"""Check tracked and unignored project text, excluding the pinned public tree."""

from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
patterns = [re.compile(r"about\s+\d+\s+ms", re.I),
            re.compile("behav" + "iour|formalis" + r"(?:e|ed|ing|ation)", re.I)]
files = subprocess.check_output(
    ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=root
).decode("utf-8").split("\0")
errors = []
for name in sorted(set(files)):
    if not name or name.startswith("public/"):
        continue
    path = root / name
    if not path.is_file():
        continue
    try:
        content = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        continue
    for number, line in enumerate(content.splitlines(), 1):
        if any(pattern.search(line) for pattern in patterns):
            errors.append(f"{name}:{number}: banned wording")
if errors:
    print("\n".join(errors), file=sys.stderr)
    raise SystemExit(1)
print("Project wording check passed (pinned public tree excluded).")
