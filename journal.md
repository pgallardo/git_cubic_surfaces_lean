# Formalization journal

A running record of the steps in formalizing *The GIT quotient of cubic surfaces via maximal destabilized families* (`GIT_cubic_surfaces.tex`) and how long each took.

Times are Pacific (UTC−8). Durations are elapsed time from timestamps, so they include waiting on downloads and builds. "About" marks a duration read off nearby timestamps rather than timed directly. Steps can overlap, so durations do not add up to the total.

## Decisions by Patricio

| Date | Decision |
| --- | --- |
| 2026-12-21 | The proofs to compare are the ones inside `GIT_cubic_surfaces.tex`. |
| 2026-12-21 | The existence of the quotient and Hilbert–Mumford need not be formalized; they may be assumed. |
| 2026-12-21 | Luna's lemma and Borel's orbit-boundary result may also be assumed. |
| 2026-12-21 | Approved the exact statements of the axioms `hilbert_mumford` and `mumford_quotient` (15:08:46). |
| 2026-12-21 | Approved the exact statement of the axiom `luna_fundamental_lemma` (17:36:00). |
| 2026-12-21 | The parts not formalized, including the last proposition on stable points, may be left out (18:50:43). |
| 2026-12-21 | Use Tau Ceti where mathlib lacks background, and modify the skills to allow it. |

## Steps

| # | Step | Start | Duration | Result |
| --- | --- | --- | --- | --- |
| 1 | Install Lean, mathlib and the Lean skills | 2026-12-21 14:09:50 | 2 min 47 s | Lean and mathlib v4.37.1, 12 skills |
| 2 | Read the article and settle which proofs to compare | 14:17:10 | about 3 min | One main proof, a second argument for stability on the slice, four main cited inputs |
| 3 | Check that Tau Ceti works with this project | 14:20:44 | about 3 min 30 s | Tag v4.37.0 builds against our mathlib in a separate test project; see below |
| 4 | Allow Tau Ceti in the skills | 14:24:12 | about 30 s | New `lean-tau-ceti` skill, small edits to `lean-workflow` and `lean-search-discovery` |
| 5 | Research the best route, by an Opus agent at high effort | 14:20 | 21 min 56 s | `notes/proof-research.md` |
| 6 | Audit of the research, by a second Opus agent at high effort | 14:43 | 12 min 53 s | `notes/proof-research-audit.md`: accepted with corrections |
| 7 | Write the blueprint, by a Sonnet agent | 14:56 | 9 min 12 s | `blueprint.md` |
| 8 | Check the blueprint and recompile the Lean drafts | 15:05:34 | about 1 min 30 s | Three arguments new in the blueprint checked on paper; one missing ingredient added to M8.2 |
| 9 | M0, M1.1–M1.3, M3.7, M6.4: move the drafts and the two approved axioms into the library, prove the missing invariance lemmas | 15:08:53 | about 1 min 45 s | Builds, no `sorry` |
| 10 | M2: one-parameter subgroups are diagonalizable, limits, `GL₄` to `SL₄`, Cor. `hmsupp`, Thm. `combinatorial` | 15:10:41 | about 3 min | `stable_iff` and `semistable_iff` proved from `hilbert_mumford` |
| 11 | M1.4, M3: one family of each kind, zeros on a line, ternary quadratic forms, singular points | 15:14:27 | about 9 min | `not_stable_iff_N1`, `not_semistable_iff_U3`, `SingularAt.exists_chart` |
| 12 | M4: power series, recognizing and excluding `A₁` and `A₂` | overlaps step 11 | about 4 min | `isTypeA_one`, `isTypeA_two`, `exists_comparison`; no project axiom |
| 13 | M5: Theorem A | done 15:27:14 | written with the end of step 12 | `thmA`, from `hilbert_mumford` only |
| 14 | M4.9, M6: Theorem B | 15:28:13 | 1 min 45 s, then checks to 15:30:16 | `thmB_orbit`, `thmB_boundary`, `thmB_fibre`, from both approved axioms |
| 15 | M7: Theorem C, elementary part (stabilizer of `f₀`, closed orbits, singular points and stability on the slice, invariants, discriminant) | 15:30:44 | 11 min, with checks, to 15:41:43 | `thmC_stab`, `thmC_normal`, `thmC_slicestab`, `thmC_sing`, `thmC_over_o`, `thmC_invariants`, `thmC_disc` |
| 16 | M8.1: add the approved Luna axiom; design of the slice model; add Tau Ceti as a dependency | 17:36:19 | about 12 min, with the first general lemmas, to 17:48 | `Axioms/Luna.lean`, `notes/m8-design.md` |
| 17 | M8.2 to M8.5: chart, slice model, étaleness, the hypotheses of Luna's lemma | 17:48 | about 26 min, to 18:14 | `etale_slice` |
| 18 | M8.6 to M8.8: the étale slice theorem | 18:14 | about 18 min, to 18:32 | `explicitslice`, `thmC_slice_ac` |
| 19 | M8.9: smoothness of the quotient at `o` | 18:32 | about 5 min, to 18:37 | `thmC_smooth` |
| 20 | M8.10: the locus of singular surfaces | 18:37 | about 3 min, to 18:40:34 with the full build | `thmC_disc_smooth`, `thmC_disc_preimage` |
| 21 | Audit of the two new statements, by an Opus agent at high effort | 18:43 | 4 min 20 s, then follow-up to 18:48:15 | `notes/m8-statement-audit.md`: faithful with caveats; `Luna/Consequences.lean` |
| 22 | Lean blueprint: LaTeX source, website, dependency graph, PDF | 2026-12-22 16:45 | about 11 min, with installation, to 16:55 | `blueprint/`; 136 declarations in 64 items, all found in Lean |

## Notes

**Step 3.** `lake update TauCeti` took 1 min 43 s. Prebuilt files exist only for Lean v4.37.0, so the download found nothing for v4.37.1, and compiling 212 Tau Ceti modules from source took 48 s. The test was done outside the project; Tau Ceti became a dependency in step 16.

**Step 4.** `lean-workflow` and `lean-search-discovery` belong to the cloned repository in `.claude/LeanAutoformalizationSkills`, so a later `git pull` there may stop on these edits. The `lean-tau-ceti` skill is a separate folder in `.claude/skills` and is not affected.

**Steps 5 and 6.** Durations are the agents' own run times. The route follows the article's proof, with five steps replaced by more elementary ones. Theorem A would rest on Hilbert–Mumford only, Theorem B also on the quotient theorem, and Luna's lemma enters only for the étale and smoothness part of Theorem C. Borel's result turned out not to be needed. The audit found no error in the proposed axioms or in the new arguments; its corrections add missing target statements and lemmas.

**Step 8.** `notes/lean-drafts/` holds the definitions, proposed axioms, target statements and the lemmas already proved. At that point nothing had been added to the Lean library.

**Steps 9 and 10.** The library has about 1250 lines. A check of all 242 constants found that 235 use only Lean's standard axioms. The other seven are the two approved axioms, `closedOrbit_of_degenerate` (uses `mumford_quotient`) and four theorems of M2 (use `hilbert_mumford`). The diagonalization, which the article states without proof, is proved in full.

**Steps 11 to 13.** Together they took 12 min 47 s, from 15:14:27 to 15:27:14. The library now has about 3150 lines. Of its 467 constants, 454 use only Lean's standard axioms; no theorem uses both project axioms. The statement of `thmA` was compared with the audited target in `notes/lean-drafts/Targets.lean`, and all definitions agree with the audited drafts. M4 was rated medium to high risk; it turned out short because mathlib already knows that power series rings are complete and Noetherian. Tau Ceti has not been needed so far. Item M4.9 (a point is not both `A₁` and `A₂`) is left for Theorem B, the only place that uses it.

**Step 14.** Patricio had not answered the question about going on to Theorem B; the work went ahead on the project goal and can be undone. The library has about 3500 lines and 494 constants, of which 471 use only Lean's standard axioms. `thmB_orbit` and `thmB_boundary` were checked against the audited statements in `notes/lean-drafts/Targets.lean`. Theorem B speaks about the set of points of the quotient, not about its structure as a projective variety. Borel's result is not used.

**Step 15.** The library has about 5500 lines and 732 constants; 707 use only Lean's standard axioms. `thmC_sing` uses `hilbert_mumford`, `thmC_over_o` uses both axioms, and the other M7 theorems use none. Every statement in `notes/lean-drafts/CTargets.lean` for Theorem B and the elementary part of Theorem C was copied and proved from the library theorem, so the statements are the audited ones (`thmC_over_o` is new and was not audited). Two arguments differ from the article: a determinant replaces the properness of projective space (planned in the blueprint), and the ring of invariants is computed by restricting to `v₃ = 0` instead of using `(ℙ¹)³ → ℙ³`. Next is M8, which needs an approved statement of Luna's lemma.

**Step 16.** `lake update TauCeti` took 1 min 23 s and the first build of the needed modules 62 s. Tau Ceti is pinned to tag v4.37.0. The modules and declarations in use are listed in `blueprint.md`, section 6; those named there were checked and use only Lean's standard axioms. Later, Lake repeated one warning ("designed for use with the module system") so often that a build log reached 3.7 GB; the line `allowNonModules = true` in `lakefile.toml` stops this, after a rebuild of the project's own files.

**Steps 16 to 20.** M8 took 64 min, from 17:36:19 to 18:40:34. The library now has about 11,200 lines, of which M8 is about 5750, and 1716 constants. Of these, 1679 use only Lean's standard axioms; the rest use one or more of the three approved axioms, and nothing else. `luna_fundamental_lemma` was used exactly as approved. There is no `sorry` and no `native_decide`. The full build after the last change took 54 s and passed.

Two statements go beyond the audited drafts, so they were audited separately in step 21: `explicitslice` (all three parts of the article's theorem, for any `H`-stable open neighbourhood) and `thmC_disc_preimage` (the preimage of the singular locus is `Δ = 0`, and the locus is closed near `o`). Not formalized: that the locus of singular surfaces is closed in the whole quotient, Corollary `dimension`, the examples, and the final proposition on stable points.

**Step 21.** The audit found every clause of the article's slice theorem present, nothing vacuous, and no finding above low severity. No existing statement was changed. Three facts that were implied but not written out became theorems (the proofs are the auditor's), and two docstrings were made more precise. The main caveats: the quotient appears near `o` only through an affine chart, and the locus of singular surfaces is proved closed only near `o`. The library now has 1720 constants, 1681 of them with standard axioms only, and the full build passes.

**Step 22.** The blueprint uses Patrick Massot's `leanblueprint` 0.0.20, installed in `.venv` in the project folder, and Graphviz 16.1.2 from Homebrew. `blueprint/build.sh` rebuilds everything and `blueprint/build.sh serve` shows the website at `http://localhost:8000`. It is local only: there is no git repository and nothing was published. The arrows of the graph are computed from the Lean statements and proofs by `blueprint/tools/sync_uses.py`, which also stops if a linked name does not exist in Lean, if a proof uses `sorry` or an unapproved axiom, or if the graph and Lean disagree about which assumed axioms a result uses. Of the 48 linked results, 33 use only Lean's standard axioms and 15 use at least one of the three assumed axioms. Three statements of the article are shown as not formalized. No Lean file and no Lake file was changed. The mathematical text was written by Claude from the article and the Lean files, and nobody else has reviewed it.
