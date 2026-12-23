#!/usr/bin/env python3
r"""Check the blueprint against Lean and write the dependencies.

Run from the project root, after `lake build`:

    python3 blueprint/tools/sync_uses.py

1. Collects the labels and \lean{...} names from blueprint/src/ch*.tex.
2. Runs Extract.lean, which fails if a name does not exist in Lean.
3. Writes the \uses{...} line after each \leanok, from the Lean statements and proofs.
4. Checks that every \leanok item is proved: no sorry, and no axiom other than Lean's three standard
   ones and the three assumed inputs.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC, TOOLS = ROOT / 'blueprint/src', ROOT / 'blueprint/tools'
KINDS = 'definition|axiom|lemma|proposition|theorem|corollary'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
ENV = re.compile(rf'\\begin\{{({KINDS})\}}.*?\\end\{{\1\}}(?:\s*\\begin\{{proof\}}.*?\\end\{{proof\}})?', re.S)


def fail(msg):
    sys.exit(f'ERROR: {msg}')


def parse():
    """All items, as (file, kind, label, decls, text)."""
    items = []
    for f in sorted(SRC.glob('ch*.tex')):
        for m in ENV.finditer(f.read_text()):
            text = m.group(0)
            label = re.search(r'\\label\{(.*?)\}', text)
            lean = re.search(r'\\lean\{(.*?)\}', text, re.S)
            if not label:
                fail(f'{f.name}: item without label: {text[:60]}')
            if bool(lean) == (r'\leftout' in text) or bool(lean) != (r'\leanok' in text):
                fail(f'{label.group(1)}: needs either \\lean and \\leanok, or \\leftout')
            decls = [d.strip() for d in lean.group(1).split(',')] if lean else []
            items.append((f, m.group(1), label.group(1), decls, text))
    return items


def with_uses(part, labels):
    part = re.sub(r'(\\leanok\n)\\uses\{[^}]*\}\n', r'\1', part)
    if labels:
        part = part.replace('\\leanok\n', '\\leanok\n\\uses{' + ', '.join(labels) + '}\n', 1)
    return part


def main():
    items = parse()
    lean_items = [i for i in items if i[3]]
    (TOOLS / '.nodes.json').write_text(json.dumps(
        [{'label': label, 'decls': decls} for _, _, label, decls, _ in lean_items]))
    if subprocess.run(['lake', 'env', 'lean', '--run', 'blueprint/tools/Extract.lean'], cwd=ROOT).returncode:
        fail('the Lean check failed')
    info = json.loads((TOOLS / '.lean_info.json').read_text())
    order = {label: n for n, (_, _, label, _, _) in enumerate(items)}
    deps = {n['label']: n for n in info['nodes']}
    kinds = {label: kind for _, kind, label, _, _ in items}
    assumed = {i[3][0]: i[2] for i in items if i[1] == 'axiom'}

    # Axioms of every declaration.
    used = {}
    for d in info['decls']:
        extra = set(d['axioms']) - STANDARD - set(assumed)
        if extra:
            fail(f"{d['name']} depends on {', '.join(sorted(extra))}")
        if (d['kind'] == 'axiom') != (kinds[d['label']] == 'axiom'):
            fail(f"{d['name']} is a Lean {d['kind']} but {d['label']} is a {kinds[d['label']]}")
        used.setdefault(d['label'], set()).update(assumed[a] for a in d['axioms'] if a in assumed)

    # The graph must show the same axioms as Lean.
    def ancestors(label, seen):
        for p in deps[label]['statement'] + deps[label]['proof']:
            if p not in seen:
                seen.add(p)
                ancestors(p, seen)
        return seen
    for label in deps:
        up = ancestors(label, set())
        if label in up:
            fail(f'the graph has a cycle through {label}')
        shown = {a for a in up | {label} if kinds[a] == 'axiom'}
        if shown != used[label]:
            fail(f'{label}: the graph shows the axioms {sorted(shown)}, Lean says {sorted(used[label])}')

    # Write \uses.
    texts = {}
    for f, kind, label, decls, text in lean_items:
        st = sorted(set(deps[label]['statement']), key=order.get)
        pf = sorted(set(deps[label]['proof']) - set(st), key=order.get)
        head, sep, proof = text.partition(r'\begin{proof}')
        if not sep and kind not in ('definition', 'axiom'):
            fail(f'{label} has no proof')
        new = with_uses(head, st) + sep + with_uses(proof, pf)
        texts[f] = texts.get(f, f.read_text()).replace(text, new)
        for l in st + pf:
            if order[l] > order[label]:
                print(f'note: {label} uses the later item {l}')
    for f, t in texts.items():
        if t != f.read_text():
            f.write_text(t)
            print(f'updated {f.name}')
    n_dark = sum(1 for l in deps if kinds[l] not in ('definition', 'axiom') and not used[l])
    n_light = sum(1 for l in deps if kinds[l] not in ('definition', 'axiom') and used[l])
    n_def = sum(1 for l in deps if kinds[l] == 'definition')
    print(f'{n_def} definitions, {len(assumed)} assumed axioms, {n_dark} results from the standard axioms only, '
          f'{n_light} results that use an assumed axiom, {len(items) - len(lean_items)} not formalized')


main()
