#!/usr/bin/env python3
"""Make web/lean/find/index.html: the Lean source of every declaration linked from the blueprint.

The blueprint links to `lean/find/#doc/<name>`. Run after sync_uses.py and plastex.
"""
import html
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WEB = ROOT / 'blueprint/web'
PROJECT = {'CubicGIT.hilbert_mumford': 'Hilbert–Mumford', 'CubicGIT.mumford_quotient': 'quotient theorem',
           'CubicGIT.luna_fundamental_lemma': "Luna's lemma"}

info = json.loads((ROOT / 'blueprint/tools/.lean_info.json').read_text())

# Where each item is in the website, and its heading.
where = {}
for page in sorted(WEB.glob('*.html')):
    if page.name.startswith('dep_graph'):
        continue
    text = page.read_text()
    for d in info['decls']:
        label = d['label']
        if label not in where and f'id="{label}"' in text:
            block = text[text.index(f'id="{label}"'):][:3000]
            cap = re.search(r'thmcaption">\s*(.*?)\s*</span>', block, re.S)
            num = re.search(r'thmlabel">\s*(.*?)\s*</span>', block, re.S)
            title = re.search(r'thmtitle">\s*(.*?)\s*</span>', block, re.S)
            name = ' '.join(m.group(1) for m in (cap, num) if m)
            where[label] = (page.name, name, title.group(1) if title else '')
missing = {d['label'] for d in info['decls']} - set(where)
if missing:
    raise SystemExit(f'ERROR: not found in the website: {sorted(missing)}')


def source(d):
    path = ROOT / (d['module'].replace('.', '/') + '.lean')
    return path, '\n'.join(path.read_text().split('\n')[d['line'] - 1:d['endLine']])


def split_proof(src, kind):
    """Statement and proof of a theorem."""
    if kind != 'theorem':
        return src, ''
    depth = 0
    for i, c in enumerate(src):
        if c in '([{⟨':
            depth += 1
        elif c in ')]}⟩':
            depth -= 1
        # `:=` outside brackets that is not part of `let x := …`
        elif depth == 0 and src.startswith(':=', i):
            line = src[src.rfind('\n', 0, i) + 1:i]
            if not re.search(r'\b(let|letI|haveI|have)\b[^;]*$', line):
                return src[:i].rstrip(), src[i:]
    return src, ''


def axioms(d):
    mine = [PROJECT[a] for a in PROJECT if a in d['axioms']]
    if d['kind'] == 'axiom':
        return '<span class="ax">assumed, not proved</span>'
    if mine:
        return 'assumed axioms used: <span class="ax">' + ', '.join(mine) + '</span>'
    return "no assumed axiom, only Lean's standard ones" if d['axioms'] else 'no axioms'


out, last = [], None
for d in info['decls']:
    if d['label'] != last:
        page, name, title = where[last := d['label']]
        out.append(f'<h2><a href="../../{page}#{d["label"]}">{name}</a> {title}</h2>')
    path, src = source(d)
    st, pf = split_proof(src, d['kind'])
    body = f'<pre>{html.escape(st)}</pre>'
    if pf:
        body += f'<details><summary>Proof ({pf.count(chr(10)) + 1} lines)</summary><pre>{html.escape(pf)}</pre></details>'
    out.append(f'<section id="doc/{html.escape(d["name"])}"><h3>{html.escape(d["name"])}</h3>'
               f'<p>{d["kind"]} in <code>{path.relative_to(ROOT)}</code>, line {d["line"]}; {axioms(d)}</p>{body}</section>')

page = f'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lean statements</title>
<style>
body {{ font: 16px/1.5 system-ui, sans-serif; max-width: 62rem; margin: 0 auto; padding: 1rem 1.25rem 60vh; color: #222; background: #fff; }}
h2 {{ font-size: 1.15rem; margin: 2.2rem 0 .4rem; }} h3 {{ font: 600 1rem ui-monospace, monospace; margin: 0; overflow-wrap: anywhere; }}
section {{ border-left: .2rem solid #ccc; padding: .3rem 0 .3rem .8rem; margin: .8rem 0; }}
section:target {{ border-color: #1c7a54; background: #f0f8f4; }}
section p {{ margin: .1rem 0 .4rem; color: #555; font-size: .9rem; }}
pre {{ font: .85rem/1.45 ui-monospace, monospace; overflow-x: auto; background: #f6f6f6; padding: .6rem .8rem; margin: .3rem 0; }}
.ax {{ color: #b3261e; font-weight: 600; }} summary {{ cursor: pointer; font-size: .9rem; }}
</style></head><body>
<p><a href="../../index.html">Blueprint</a> · <a href="../../dep_graph_document.html">Dependency graph</a></p>
<h1>Lean statements</h1>
<p>The {len(info["decls"])} Lean declarations linked from the blueprint, copied from the project's source files.
The axioms are those that Lean reports for each declaration.</p>
{chr(10).join(out)}
</body></html>
'''
(WEB / 'lean/find').mkdir(parents=True, exist_ok=True)
(WEB / 'lean/find/index.html').write_text(page)
print(f'Lean page: {len(info["decls"])} declarations')
