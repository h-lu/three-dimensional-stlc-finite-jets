#!/bin/sh
# Build the paper from scratch. Keep the last successful PDF on errors.
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
mkdir -p .build
work=$(mktemp -d .build/run.XXXXXXXX)
printf 'Build logs in %s\n' "$work"
export TMPDIR="$PWD/.build"
export TEXMFVAR="$PWD/.build/texmf-var"
export TEXMFCONFIG="$PWD/.build/texmf-config"
export XDG_CACHE_HOME="$PWD/.build/cache"
export SOURCE_DATE_EPOCH=1797697258
export FORCE_SOURCE_DATE=1
export TZ=UTC
# Compile the source snapshot under a constant relative output name.
# pdfTeX uses the output name when it creates the document identifier.
cp ./*.tex "$work/"
for pass in 1 2 3 4
do
  (cd "$work" && pdflatex -interaction=nonstopmode -halt-on-error \
      -file-line-error -recorder -no-shell-escape -output-directory=. main.tex) \
      > "$work/pass-$pass.txt" || {
    tail -n 50 "$work/pass-$pass.txt"
    exit 1
  }
  if [ "$pass" -eq 1 ]
  then
    continue
  fi
  stable=yes
  for file in main.aux main.toc main.out
  do
    if ! cmp -s "$work/$file" "$work/$file.prev"
    then
      stable=no
      cp "$work/$file" "$work/$file.prev"
    fi
  done
  if [ "$stable" = yes ] && ! grep -E 'Rerun to get|Label\(s\) may have changed' "$work/main.log" >/dev/null
  then
    break
  fi
done
if [ "$stable" != yes ]
then
  printf 'Cross-references did not stabilize in four passes. Kept the previous PDF.\n' >&2
  exit 1
fi
if grep -nE 'Warning:|Overfull|Undefined control sequence|Missing character|^!' "$work/main.log"
then
  printf 'Check %s/main.log. Kept the previous PDF.\n' "$work" >&2
  exit 1
fi
pdfinfo "$work/main.pdf" > "$work/info.txt"
grep -E 'Pages:|Page size:|File size:' "$work/info.txt"
if ! grep -Eq '^Page size:.*\(A4\)' "$work/info.txt"
then
  printf 'Expected A4 pages. Kept the previous PDF.\n' >&2
  exit 1
fi
cp "$work/main.pdf" main.pdf
