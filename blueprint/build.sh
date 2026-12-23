#!/bin/bash
# Build the blueprint: website in blueprint/web, PDF in blueprint/print/print.pdf.
#
#   blueprint/build.sh          check against Lean, then build website and PDF
#   blueprint/build.sh serve    show the website at http://localhost:8000
#
# Needs Graphviz (`brew install graphviz`), a TeX installation, and leanblueprint in .venv:
#   python3 -m venv .venv
#   CFLAGS="-I$(brew --prefix graphviz)/include" LDFLAGS="-L$(brew --prefix graphviz)/lib" \
#     .venv/bin/pip install leanblueprint
# The `leanblueprint` command itself needs a git repository, so this script calls the same tools directly.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$PWD/.venv/bin:$PATH"

if [ "${1:-}" = serve ]; then
  exec python3 -m http.server "${2:-8000}" --bind 127.0.0.1 --directory blueprint/web
fi

lake build
python3 blueprint/tools/sync_uses.py
mkdir -p blueprint/web blueprint/print
(cd blueprint/src && latexmk -interaction=nonstopmode -halt-on-error -output-directory=../print > ../print/build.log 2>&1) \
  || { tail -40 blueprint/print/build.log; exit 1; } &
pdf=$!
(cd blueprint/src && plastex -c plastex.cfg web.tex)
python3 blueprint/tools/lean_page.py
wait $pdf
echo "Built blueprint/web/index.html and blueprint/print/print.pdf"
