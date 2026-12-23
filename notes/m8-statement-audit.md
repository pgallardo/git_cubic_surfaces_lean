# Statement audit: `explicitslice` and `thmC_disc_preimage`

Date: 2026-12-21. The auditor did not write the statements. Only statements and definitions were judged, not proofs. There is no manifest, so the manifest, freezing and sealing steps of the audit skill were skipped.

**Labels.** *[Lean]*: compiled against the built library in a scratch file. *[read]*: checked by reading the source and by hand.

## Verdicts

| Statement | Article | Verdict |
|---|---|---|
| `CubicGIT.explicitslice`, `GITCubicSurfaces/Luna/Slice.lean:207` | Thm. `explicitslice`, ll. 558–570 | **Faithful with caveats.** Every clause of (a), (b), (c) is present. `Mbar` appears only through an affine chart (F1), and three facts are implied rather than stated (F2–F4). |
| `CubicGIT.thmC_disc_preimage`, `GITCubicSurfaces/Luna/Disc.lean:269` | Cor. `discriminant`, ll. 770–776, without the last sentence (l. 777) | **Faithful with caveats.** The preimage statement is complete near `0`. Closedness is proved only near `o`, not in all of `Mbar` (F5). |
| `CubicGIT.thmC_disc_smooth`, `Luna/Disc.lean:307` | last sentence, l. 777 | Matches. Smoothness is expressed as regularity of the local ring (F8). |

No clause was found to be vacuous, no hypothesis unsatisfiable, and no hypothesis goes beyond the article once the choice of chart is accepted.

**Axioms** *[Lean]*. `explicitslice`, `thmC_disc_preimage`, `thmC_disc_smooth` and `thmC_slice_ac` each depend on exactly `propext`, `Classical.choice`, `Quot.sound`, `hilbert_mumford`, `mumford_quotient`, `luna_fundamental_lemma`. There is no `sorryAx`.

## 1. Binders

| Binder | Bin | Remark |
|---|---|---|
| `k` algebraically closed, characteristic 0 | standing | l. 64 |
| `D : ChartData k`; in `Disc.lean` unbundled as `d, hd, I, hI, hinv, h₀` | typing (choice of chart) | An invariant `I` of degree `d > 0` with `I(f₀) ≠ 0`, that is, the affine neighbourhood `D₊(I)` of `o`. The proof in the article also starts from a chosen `U₀` (l. 580). The theorem holds for every such `I`. *[Lean]* `ChartData k` is nonempty, from `f₀_semistable`. |
| `E`, `h0 : 0 ∈ openSet E` | source | Every Zariski open subset of `W` is some `openSet E`. |
| `hH` | source | `H`-stability of the neighbourhood. |

Excess hypotheses: none.

## 2. Definitions

| Definition | Finding |
|---|---|
| `glAct`, `subst` | Substitution `x_j ↦ Σ_i g_ij x_i`, a left action. *[read]* |
| `sliceAt` | *[Lean]* Equals `xyz + w³ + Σ u_i x_i³ + Σ v_i x_i² w`. |
| `hMat σ a`, `sliceAct` | *[Lean]* `hMat 1 a = diag(a₁,a₂,a₃,1)`. With `∏ a_i = 1` these matrices are `H` of Lemma `stab`; `T` acts by `u_i ↦ a_i³u_i`, `v_i ↦ a_i²v_i` as in l. 554. *[read]* |
| `chartRing d I` | `(k[V]^G[1/I])₀ = 𝒪(D₊(I))`. The generating set is already a subalgebra (`chartRing_exists`). *[read]* |
| `chartEval` | Value at `π([f])`. *[Lean]* For `f, f'` in the chart, all values agree iff `GITEquiv f f'`. So `chartRing` and the set-level `Mbar` of Theorem B have the same points here. |
| `XI`, `ringA` | Functions `P/Iⁿ` with `deg P = nd` on `{I ≠ 0} ⊂ V`: the coordinate ring of `X = π⁻¹(D₊(I)) ⊂ ℙV`. *[Lean]* Its `k`-points are the forms with `I(f) ≠ 0`, up to scalars. |
| `invAlg`, `HInvariant`, `invEval` | `k[W]^H`. `Localization.Away θ` over it is `𝒪(W°//H)` for `W° = {θ ≠ 0}`. *[Lean]* Values at points of `W°` separate its elements. |
| `Yp`, `ringB θ`, `Rel` | Regular functions on `GL₄ × W°` constant on the orbits of `kˣ × H`, where `(g·d·h, s) ∼ (g, h·s)`. *[Lean]* All its `k`-points come from points `(g, s)`. |
| `SL(4,k)` actions | `(g•F)(x) = F(g⁻¹x)`, acting on `Yp` by left multiplication on the first factor. *[read]* |
| `IsEtaleHom` | *[Lean]* Equal by definition to mathlib's `RingHom.Etale` (formally étale and finitely presented). |
| `ClosedOrbit`, `HClosed` | Closed orbit in `ℙV^ss`, tested with homogeneous polynomials; closed orbit in `W`, tested with all polynomials. *[read]* |
| `discInv` | *[Lean]* Equals `64A³ + 432E₁ + 2916E₂ + 19683B²` and equals `Δ₁Δ₂Δ₃`. `invGen = ![A, B, E₁, E₂]`, and `E₁, E₂` satisfy the `σ`-expansion of Theorem `local`. |
| `singIdeal` | Functions on the chart that vanish at every `f` with `I(f) ≠ 0` and `{f = 0}` singular. Such `f` are semistable. The ideal is radical, so it carries the reduced structure. *[read]* |
| `RegularQuotient` | `R/J` is a regular local ring (mathlib) with `ringKrullDim = n`. *[read]* |

**`GL₄`, `SL₄` and `PGL₄`.** The model is right for `Γ = PGL₄`. `ringB` divides `GL₄ × W°` by `kˣ × H`, and `(GL₄ × W°)/(kˣ × H) = PGL₄ ×^H W°`. Invariants are taken under `SL(4,k)`, which maps onto `PGL₄(k)`; its centre acts trivially on both rings. The stabilizer clause uses matrices in `GL₄` up to a scalar `e`, that is, elements of `PGL₄`. *[read]*

## 3. Theorem `explicitslice`, clause by clause

| Article | Lean | Status |
|---|---|---|
| Every `H`-stable open neighbourhood of `0` | all `E` with `h0`, `hH` | present |
| contains an `H`-saturated affine open neighbourhood `W°` of `0` | `W° = {θ ≠ 0}` with `θ` invariant, `θ(0) ≠ 0`, inside `openSet E` | present; saturated and affine by its form, not mentioned in the docstring (F4) |
| (a) `F_{u,v}` semistable on `W°` | `Semistable (sliceAt s)` | present |
| (a) `s` induces `s̄ : W°//H → Mbar` | `ψ`, with `(invEval θ s).comp ψ = chartEval (sliceAt s)` | present, into the chart `D₊(I)` (F1). *[Lean]* This determines `ψ`. |
| (a) `s̄` étale | `IsEtaleHom ψ` | present |
| (a) `s̄(0) = o` | the previous clause at `s = 0` | implied, not a clause (F2). *[Lean]* It follows with `sliceAt_zero`. |
| (b) affine open neighbourhood `U` of `o` | `U = {h ≠ 0} ⊂ D₊(I)`, with `h(o) ≠ 0` | present |
| (b) the map `[γ,s] ↦ γ·[F_s]` | `Φ`, `(Φ F)(g,s) = F(g·F_s)` | present. The clause has a premise `hp`; *[Lean]* `hp` holds at every point, so the clause is not vacuous and determines `Φ`. |
| (b) the map lands in `π⁻¹(U)` | `h(F_s) ≠ 0` for `s ∈ W°` | present on points. *[Lean]* From the statement alone, `ψ h` is a unit, so the ring maps factor through `U` and `π⁻¹(U)`. |
| (b) strongly étale: the quotient map is étale | `IsEtaleHom ψ`; `incl` and `j` are injective with image the `SL₄`-invariants, so `ψ` is `φ//Γ` | present |
| (b) strongly étale: `Y ≅ X ×_{X//Γ} Y//Γ` | `IsPushout incl ψ Φ j` | present, over `D₊(I)` instead of `U` (F3) |
| (b) étale | `IsEtaleHom Φ` | present, and also a consequence of the two rows above |
| (b) surjective onto `π⁻¹(U)` | every `f` with `h(f) ≠ 0` is `c·g·F_s` with `s ∈ W°` | present, on closed points, which is the article's convention (l. 101) |
| (c) the stabilizers agree | for `det g` a unit: `g` fixes `[F_s]` iff `g = e·hMat σ a` with `∏ a_i = 1` and `(σ,a)·s = s` | present |
| (c) orbit closed iff `H·(u,v)` closed | `ClosedOrbit (sliceAt s) ↔ HClosed s` | present |

## 4. Corollary `discriminant`, clause by clause

| Article | Lean | Status |
|---|---|---|
| `𝒟` is the image of the semistable singular surfaces | `singIdeal`, the vanishing ideal of `𝒟` in the chart | present, in the chart |
| `𝒟` is closed | for `f` in `{h ≠ 0}`: all of `singIdeal` vanishes at `f` iff `{f = 0}` is singular | **only near `o`** (F5) |
| near `0` the preimage of `𝒟` under `s̄` is `Δ₁Δ₂Δ₃ = 0` | on points: `F_s` singular iff `Δ(s) = 0`; on ideals: equality of radicals | present. The point clause says "`F_s` is singular", not "`s̄(s) ∈ 𝒟`". *[Lean]* The second form follows from the statement (F6). |
| `Δ₁Δ₂Δ₃ = 64A³ + 432E₁ + 2916E₂ + 19683B²` | the right side is the definition of `discInv`; the equality is `thmC_disc` and `discInv_val` | present, in separate lemmas |
| `W°` as in Theorem `explicitslice` | a new `θ` | see F7 |
| `𝒟`, reduced, is smooth of dimension 3 at `o` | `thmC_disc_smooth` | present (F8) |

**The closedness clause is only local, and its docstring says so:** "this locus is closed in a neighbourhood `{h ≠ 0}` of `o`" (`Disc.lean:266–268`). The docstring does not say that the article claims more; `blueprint.md` §9 item 2 does.

## 5. Findings

No finding is of high or medium severity.

| # | Severity | Where | Finding | Fix |
|---|---|---|---|---|
| F1 | low, by design | `Slice.lean:207`, `Defs/Chart.lean:20` | `Mbar` is never built as a variety. `s̄` is a map to the chart `D₊(I)`, and the link between `chartRing` and `Mbar = Proj k[V]^G` is by definition only. `blueprint.md` §9 item 7 discloses that the comparison with `GITEquiv` is not stated. | Say in the docstring that the target is the chart. Add the lemma "`chartEval` agrees iff `GITEquiv`"; a proof of about 35 lines compiled in this audit. |
| F2 | low | `Slice.lean:199`, `215` | `s̄(0) = o` is in the docstring but is not a clause. It follows in one line. | Add `(invEval θ 0 _).comp ψ = chartEval D.d D.I f₀ D.h₀` as a clause or corollary. |
| F3 | low | `Slice.lean:222–232` | The fibre square is over `D₊(I)`, while the article's is over `U`. The two are equivalent because `ψ h` is a unit, but the statement gives only `h(F_s) ≠ 0` at points. The proof has `IsUnit (N.ψ h)` available and drops it. | Replace or supplement line 229 by `IsUnit (ψ h)`. |
| F4 | info | `Slice.lean:194–206` | The docstring does not say that `{θ ≠ 0}` is the `H`-saturated affine neighbourhood of the article. | Add half a sentence. |
| F5 | low, already disclosed | `Disc.lean:266–278` | Closedness of `𝒟` in all of `Mbar` is not formalized. | Add "closedness in all of `Mbar` is not formalized" to the docstring. A proof would need Theorem `quotient`(b), which is not assumed. |
| F6 | low | `Disc.lean:273` | The first clause characterizes singular `F_s`, not points of `s̄⁻¹(𝒟)`. These agree because a fibre of `π` over `𝒟` near `o` contains only singular surfaces, which the other clauses imply. | Optionally add the corollary: `Δ(s) = 0` iff some singular semistable `f` has `GITEquiv (sliceAt s) f`. |
| F7 | low | `Disc.lean:271` | `θ` is not tied to the `θ` of `explicitslice`. This loses nothing: `explicitslice` applies inside `{θ ≠ 0}`, and *[Lean]* the point clause then holds on its `W°`. That the equality of radicals restricts as well was checked by reading. | One sentence in the docstring, or a `θ₀` parameter. |
| F8 | info | `Defs/Chart.lean:67` | "Smooth of dimension 3" is stated as "regular local ring of dimension 3". They agree at a `k`-point over an algebraically closed field. | None needed; a docstring remark would help. |

## 6. What was not checked

- The proofs, beyond the fact that the built library loads and the axiom lists above.
- Whether the three axioms are correctly stated; they were only identified by name.
- In Lean: the base change from `D₊(I)` to `U` (F3), and the restriction of the radical equality to a smaller `W°` (F7). Both were checked by reading.
- Any comparison with a construction of `Proj k[V]^G` or of `Γ ×^H W°` as schemes; the library has none.

The Lean checks were run with `lake env lean` on two scratch files outside the project. They compile without errors and are not kept in the project.

## Follow-up (added after the audit, not by the auditor)

F1, F2, F3 and F6: `chart_iff_git`, `explicitslice_base` and `thmC_disc_image` were added in `GITCubicSurfaces/Luna/Consequences.lean`, with the proofs from this audit. F4 and F5: docstring sentences added. F7 and F8: left as they are. No existing statement was changed.
