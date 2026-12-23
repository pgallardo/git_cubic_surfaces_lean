---
name: lean-tau-ceti
description: Use when background needed for this project is missing from Mathlib. Covers searching Tau Ceti (taucetiproject.org), checking that its declarations fit, and adding it as a pinned Lake dependency next to the project's Mathlib.
---

# Using Tau Ceti for background missing from Mathlib

Patricio, the author of this project, asked on 2026-12-21 for Tau Ceti to be used when Mathlib lacks something. That covers adding the pinned dependency below. It does not cover changing the Lean toolchain or the Mathlib version.

Tau Ceti (https://taucetiproject.org, https://github.com/TauCetiProject/TauCeti, Apache-2.0) is a large Lean library built on Mathlib. AI agents write and review it. Its CI rejects `sorry` and non-standard axioms, so its proofs are checked, but a definition or statement can still say something other than its docstring claims.

## Order of preference

1. Mathlib.
2. Tau Ceti, when it has the result in a form we can connect to our definitions for less work than proving it here.
3. A proof in this project.

An assumed input (`axiom`) is only for results Patricio has approved assuming. If Tau Ceti turns out to prove one of them, say so, since that could remove the axiom.

## Versions

| Item | Value |
| --- | --- |
| This project | Lean and Mathlib v4.37.1 |
| Tau Ceti tag to pin | `v4.37.0` |

Tau Ceti has no `v4.37.1` tag. Its `v4.37.0` tag is built on the Mathlib commit immediately before Mathlib `v4.37.1`, and the only difference between the two is the `lean-toolchain` file. On 2026-12-21 a separate test project with this pair built `TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit` and `TauCeti.Algebra.AlgebraicGroup.LinearlyReductive`, and a file importing the first together with all of `Mathlib` compiled. Other modules have not been tested.

Never pin `main` or an untagged commit: the Tau Ceti README says those are not security-audited. If the project's toolchain changes, choose the tag again.

## Searching

- API docs and atlas: start at https://taucetiproject.org.
- Source: search the package under `.lake/packages/TauCeti/TauCeti` once it is a dependency. Before that, clone the tag into a scratch directory outside the project:

```bash
git clone --filter=blob:none --branch v4.37.0 https://github.com/TauCetiProject/TauCeti <scratch>/TauCeti
```

Relevant folders here: `Algebra/AlgebraicGroup`, `AlgebraicGeometry/GroupAction`, `AlgebraicGeometry/Quotient`, `RepresentationTheory`.

## Adding the dependency

Add it only when a module is about to be imported. In `lakefile.toml`, keep the Mathlib entry and add, after it:

```toml
[[require]]
name = "TauCeti"
git = "https://github.com/TauCetiProject/TauCeti"
rev = "v4.37.0"
```

Then run:

```bash
lake update TauCeti
```

Check afterwards that `lean-toolchain` is still v4.37.1 and that `lake-manifest.json` still has Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Restore both files if not. In the test this command took 1 min 43 s.

Tau Ceti's prebuilt files exist only for Lean v4.37.0, so `lake cache get --package=TauCeti` finds nothing on v4.37.1 and Lake compiles the modules we import, plus whatever they import. In the test, 212 Tau Ceti modules took 48 s on this machine.

The site's front page says not to require Mathlib separately. That advice is for projects that let Tau Ceti choose the Mathlib version. Here Mathlib stays pinned to v4.37.1.

## Before relying on a declaration

1. Read the definition and theorem in the source, including every definition the statement uses. Do not go by the name or the docstring.
2. `#check` it and run `#print axioms` on it in an untracked probe file. Only `propext`, `Classical.choice` and `Quot.sound` should appear.
3. Compare the setting. Much of Tau Ceti's algebraic group theory uses schemes, Hopf algebras and comodules. Estimate the work of connecting that to our concrete polynomials and matrices, and count it as part of the cost.
4. Import the specific module, not `TauCeti`, whose root file does not import the library.
5. Record the tag, module, declaration and use in `blueprint.md`, and the time spent in `journal.md`.
