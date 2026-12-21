#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")/.."

case "${1:-}" in
  ""|--clean) ;;
  *) echo "Usage: bash scripts/check.sh [--clean]" >&2; exit 2 ;;
esac

echo '3049bee1d8a2bd03281637ff2368f276ec5f07a4b26886c2c08fcf57014270be  ../paper/paper.pdf' | sha256sum --check
python3 - <<'PAPER_CHECK'
import hashlib
import pathlib
import re
source = pathlib.Path('../paper/latex/intro.tex').read_bytes()
theorem = re.search(rb'\\begin\{theorem\}\\label\{thm:main\}(.*?)\\end\{theorem\}', source, re.S)
if not theorem or hashlib.sha256(theorem[1]).hexdigest() != '0319a143cae905a6b35f87a6c2952fe5d5d3d01912cbb7ad4feae3cc26f16332':
    raise SystemExit('The public preprint theorem statement changed')
print('Public Theorem 1.2 statement matches the audited text')
PAPER_CHECK
lake env lean --version
python3 - <<'PY'
import json
import pathlib
import re
import subprocess

manifest = json.loads(pathlib.Path('lake-manifest.json').read_text())
for package in manifest['packages']:
    path = pathlib.Path(manifest['packagesDir']) / package['name']
    actual = subprocess.check_output(['git', '-C', path, 'rev-parse', 'HEAD'], text=True).strip()
    if actual != package['rev']:
        raise SystemExit(f"pin mismatch in {path}: {actual}")
    subprocess.run(['git', '-C', path, 'diff', '--exit-code', 'HEAD', '--'], check=True,
                   stdout=subprocess.DEVNULL)
    print(package['name'], actual)
for source in [pathlib.Path('STLC3.lean'), *pathlib.Path('STLC3').rglob('*.lean')]:
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b', source.read_text()):
        raise SystemExit(f'Inspect flagged source: {source}')
PY

if [[ "${1:-}" == --clean ]]; then
  # Reuse the pinned packages only. Leave the usual build and previous checks intact.
  root=$PWD
  work=$(mktemp -d "$root/.lake/verify.XXXXXXXX")
  echo "Fresh project build in $work"
  mkdir "$work/.lake"
  ln -s "$root/.lake/packages" "$work/.lake/packages"
  for item in STLC3 STLC3.lean scripts lakefile.toml lake-manifest.json lean-toolchain; do
    ln -s "$root/$item" "$work/$item"
  done
  cd "$work"
  unset LEAN_PATH
  test ! -e .lake/build
fi

lake --wfail build
test -s .lake/build/lib/lean/STLC3/Theorem12.olean
lake env lean scripts/Interfaces.lean
lake env lean scripts/PaperStatement.lean
lake env lean scripts/Check.lean
lake env lean scripts/Inspect.lean | tee .lake/inspection.log
python3 - <<'PY'
import pathlib
root = pathlib.Path('STLC3')
expected = {'STLC3'} | {'.'.join(p.with_suffix('').parts) for p in root.rglob('*.lean')}
lines = pathlib.Path('.lake/inspection.log').read_text().splitlines()
actual = {s.split()[1] for s in lines if s.startswith('module ')}
if expected != actual:
    raise SystemExit(f'module mismatch {expected ^ actual}')
print(f'Module coverage passed for all {len(expected)} modules')
PY
lake env leanchecker --fresh -v STLC3
echo 'Lean kernel replay passed (leanchecker --fresh STLC3)'
