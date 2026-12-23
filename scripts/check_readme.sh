#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/lean-leanquill"
cp -R Leanquill Leanquill.lean LeanquillSqlite LeanquillSqlite.lean \
  lean-toolchain lakefile.toml "$work/lean-leanquill/"
if [ -d .lake/packages/leansqlite ]; then
  mkdir -p "$work/lean-leanquill/.lake/packages"
  cp -R .lake/packages/leansqlite "$work/lean-leanquill/.lake/packages/"
else
  cp lake-manifest.json "$work/lean-leanquill/"
fi
mkdir "$work/consumer"
cp lean-toolchain "$work/consumer/"
python3 - README.md "$work/consumer/lakefile.toml" "$work/consumer/Main.lean" <<'PY'
from pathlib import Path
import re
import sys

readme_path, toml_out, lean_out = map(Path, sys.argv[1:4])
blocks = {"toml": [], "lean": []}
open_fence = re.compile(r"^```([A-Za-z0-9_-]*)[ \t]*$")
close_fence = re.compile(r"^```[ \t]*$")

current_lang = None
current_lines = []
for line in readme_path.read_text().splitlines():
    if current_lang is None:
        m = open_fence.match(line)
        if m:
            current_lang = m.group(1)
            current_lines = []
    elif close_fence.match(line):
        if current_lang in blocks:
            blocks[current_lang].append("\n".join(current_lines).strip("\n"))
        current_lang = None
        current_lines = []
    else:
        current_lines.append(line)

if current_lang is not None:
    raise SystemExit(f"Unclosed '{current_lang}' code fence in {readme_path}")

for lang in ("toml", "lean"):
    found = blocks[lang]
    if len(found) != 1:
        raise SystemExit(f"Expected exactly 1 ```{lang} block in {readme_path}, found {len(found)}")
    if not found[0].strip():
        raise SystemExit(f"Extracted ```{lang} block in {readme_path} is empty")

toml_src = blocks["toml"][0]
rewritten = re.sub(
    r'git\s*=\s*"https://github\.com/conao3/lean-leanquill"\nrev\s*=\s*"[^"]+"',
    'path = "../lean-leanquill"',
    toml_src,
)
if rewritten == toml_src and 'path = "../lean-leanquill"' not in toml_src:
    raise SystemExit("Expected leanquill git/rev or local path require in README toml block")

toml_out.write_text('name = "consumer"\n' + rewritten + "\n")
lean_out.write_text(blocks["lean"][0] + "\n")
PY
cd "$work/consumer"
if [ -d "$work/lean-leanquill/.lake/packages/leansqlite" ]; then
  python3 - "$work/lean-leanquill/lakefile.toml" "$work/lean-leanquill/.lake/packages/leansqlite" <<'PY'
from pathlib import Path
import re
import sys

lf = Path(sys.argv[1])
ls_path = sys.argv[2]
text = lf.read_text()
text = re.sub(
    r'git\s*=\s*"https://github\.com/leanprover/leansqlite"\nrev\s*=\s*"[^"]+"',
    f'path = "{ls_path}"',
    text,
)
lf.write_text(text)
PY
fi
lake update
lake build --wfail Leanquill LeanquillSqlite
lake env lean -DwarningAsError=true Main.lean
