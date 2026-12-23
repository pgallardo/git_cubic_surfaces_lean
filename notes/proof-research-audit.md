# Audit of `proof-research.md`

Date: 2026-12-21. Independent of the author of the report. "l." = line of `GIT_cubic_surfaces.tex`; "§" = section of the report.

## Verdict: ACCEPT WITH CORRECTIONS

No blocking error. I tried to refute every axiom and every new argument and could not. The three proposed axioms are true under our definitions and no stronger than what was approved. The corrections concern the target statements (Theorem B is incomplete, most of Theorem C has no Lean statement) and missing lemmas in the plan.

## 1. Findings

### Must fix

**F1. Most of Theorem C has no Lean statement.** (§1.3, §5)
- *Evidence.* `Targets.lean` contains only `thmC_slice`. There is no statement for the stabilizer, the normal space, Prop. `slicestab`, the singular points in Prop. `sing`, `k[W]^H`, the discriminant, smoothness of Mbar at `o`, smoothness of the singular locus, or the étale slice. The report admits this only for `explicitslice` (§5.5). Also, the neighbourhood `θ ≠ 0` in `thmC_slice` is not required to be `H`-stable, while the article's is `H`-saturated.
- *Correction.* Use the statements in §4.3 and §4.4 below; they compile. `thmC_sing` replaces `thmC_slice` and asks for an `H`-invariant `θ`. Smoothness is stated through the local ring of the chart `D₊(I)`, so no scheme is needed.
- *Still open.* Theorem `explicitslice` (b), the fibre-product square for `Γ ×^H W°`, is not stated by the report or by me. It must be written before M8.

**F2. Theorem B target is weaker than Theorem B.** (§1.3)
- *Evidence.* (i) "which has three `A₂` points" (l.74) is absent. (ii) `thmB_boundary` takes `Semistable f` as a hypothesis, so it does not say that the fibre consists of the surfaces whose singularities are `A₁` or `A₂` with at least one `A₂`. That needs Theorem A as well.
- *Correction.* Add `thmB_f₀_sing` and `thmB_fibre` (§4.3). Keep the first half of `thmB_boundary`.

**F3. Needed lemmas missing from the milestones.** (§3.3, §6)
- `A₁` and `A₂` exclude each other at a point. `thmB_fibre` and `thmC_sing` use this: `∃ p` of type `A₂` must give "not stable", that is, `p` is not of type `A₁`. It follows from the degree-2 argument in §3.3, but `IsTypeA` allows different charts for the two types. Add to M4.
- Transport under coordinate changes: type `A_n` and `SingularAt` for `g • f` against `f`. For `A_n` this is a formal consequence of `subst_mul`; I proved it (`isTypeA_smul`, §4.1). For singular points the value part is proved (`eval_subst`); the chain rule for the partials remains. Add to M3.
- Passing from `GL₄` to `SL₄` for stability and semistability (l.121–123, 325). §2.4 lists the fact but no milestone contains it. Add to M2.

### Minor

**F4. One clause of `mumford_quotient` is avoidable.** (§2.2, §4)
- The first clause (every fibre contains a closed orbit) is used only to close the orbit of `f₀`. Saturation alone suffices. If `h` is semistable and in the closure of `G·f₀`, then `h` is not stable by saturation, so `h ~ wxy + z³ + u₁x³ + u₂y³ + v₁x²z + v₂y²z`. All 15×15 minors of the matrix of `gl₄·h` vanish, because they vanish on `G·f₀`. But `rank(gl₄·h) = 16 − #{i : (uᵢ,vᵢ) = (0,0)}`, so `h ~ f₀`.
- Checked: the reduction to this rank statement compiles (`closedOrbit_of_rank`, §4.2). I did the rank formula by hand and confirmed it by computer for all 16 vanishing patterns.
- Rough extra cost 200–300 lines. This is optional: the report's axiom is correct. If the user wants the smallest axiom, use `mumford_saturation`.

**F5. What `mumford_quotient` assumes should be said openly.** (§2.3)
- The article's Theorem 2.2 speaks of a map `π` to some projective variety. The axiom speaks of `GITEquiv`, equality of the vanishing of homogeneous invariants. These agree because MFK construct Mbar as `Proj k[V]^G`; equivalently, by parts (a), (c) and separation of closed invariant sets by invariants. Put this in the docstring shown to the user.

**F6. "Without the quotient axiom" is overstated.** (§4, last paragraph)
- That sketch closes the orbit of `f₀`. It does not give `thmB_boundary`, which needs an invariant separating a stable orbit from `f₀`, hence reductivity.

**F7. Chart independence can be avoided.** (§1.2, §3.3)
- After a linear change with `p = e₃` and `f = wQ + c`, *every* chart at `p` has local equation `(1+ℓ)·Q(L) + c(L)`, with `ℓ` linear and `L` three independent linear forms. Prove the negative statements for this shape. In degree 3 restrict to the line `L₀ = L₁ = 0`. Neither Lemma G nor the "cube of a unit" is then needed for the negative direction. Lemma G stays necessary for the positive direction.

**F8. Discharging Hilbert–Mumford later.** (§2.5)
- Two steps are missing. Smith form over `O` needs denominators cleared first, since `g ∈ SL₄(K)`. The value group is an arbitrary ordered abelian group, so one must pass to integer weights (for example, by running Props. `maxN`, `maxU` over that group). Not part of the current plan.

**F9. Algebraic independence of `A, B, E₁, E₂`.** (§5.4)
- The step from `E₀,…,E₃` to `A, B, E₁, E₂` (l.766) is not mentioned as work. It needs a transcendence-degree argument or the direct sum of Step 1. Include it in the 350 lines.

**F10. Tau Ceti names.**
- `exists_smith_normal_form_of_preValuationRing` is in the namespace `Matrix`; `Smooth.of_comp_surjective` is in `AlgebraicGeometry`.

**F11. User decision to record.** The plan was one axiom per cited input. The report's recommendation gives three axioms, not four, since Borel is dropped. I agree with it.

## 2. Results by audit item

### 2.1 Axioms

| Axiom | Result |
|---|---|
| `hilbert_mumford` | True consequence of MFK 2.1; only the hard implications; no article content. The easy converses compile without axioms, which rules out a sign or left/right error. `f = 0` is excluded and is not semistable [Lean]; the trivial 1-PS fails the non-triviality clause and never has limit 0 for `f ≠ 0` [Lean]. Closed orbit in `P V^ss` plus finite stabilizer of `[f]` matches Hoskins, Lemma 5.9, which I read |
| `mumford_quotient` | True; see F4 and F5. With `h = f` it is trivial, so nothing is gained from degenerate use. It matches Hoskins, Thm. 5.6 and Lemma 5.13, which I read |
| `luna_fundamental_lemma` | True consequence of Luna's lemma for `SL₄`; matches Kraft 4.3.4, which I read. The pushout square has the right orientation. For the trivial action it reduces to "étale at `y` implies étale near `y`". Regularity of the action, finite type (from `Algebra.Smooth`) and `θ(y) ≠ 0` are all present. An affine image is recovered by replacing `θ` with `θ·φ(a)` for `a ∈ A^G` |
| `borel_boundary_dim`, `borel_boundary` | True, and not needed. Do not add |

I found no contradiction: natural subtraction and division do not occur, and the universe levels only require `A`, `B` in the universe of `k`, which is enough here.

- *Theorem A uses only Hilbert–Mumford:* confirmed by tracing the proof. "Not all points `A₁`" implies "not stable" uses no axiom; the converse uses the axiom. The same holds for semistability.
- *Borel is unnecessary:* confirmed. `closedOrbit_of_degenerate` recompiles and depends on `mumford_quotient` and standard axioms only. The second use of Borel (l.632) is replaced by §5.2, also confirmed.

### 2.2 Deviations of the targets from the article

| Statement | Deviation | Verdict |
|---|---|---|
| `thmA` | `k`-algebra isomorphism of power series quotients in place of "complete local ring isomorphic to" | Faithful. Covers all singular points, any position, non-reduced surfaces |
| `Stable`, `Polystable` | None | Faithful |
| `ClosedOrbit` | Closure by homogeneous polynomials | Equals the Zariski closure in `P V^ss` |
| `thmB_orbit` | None, apart from the `A₂` points (F2) | Faithful |
| `thmB_boundary` | Set-level Mbar, no variety structure; F2 | Correct with F2 |
| `thmC_slice` | F1 | Replace |

### 2.3 New arguments, redone line by line

| Argument | Result |
|---|---|
| Lemma F (fixed point) | Correct. `h − sZ² ∈ m³` gives `a, b ∈ m²`; the contraction gains one order. Truncated iteration checked on 20 random `h` up to degree 7 |
| Rank 3, `A₂`, roots of units | Correct |
| Negative direction, degrees 2 and 3 | Correct. Only the polynomial `XY + Z^{n+1}` is transported, so continuity of the isomorphism is not needed |
| 35×35 determinant | Correct. `M(0)` is diagonal with entries 1 and 3, checked by computer; the zero locus is exactly "singular point outside `O₁∪O₂∪O₃`" |
| Prop. `slicestab` (a) | Correct in all four cases; every sixth root of 1 is a cube root of 1 times a sign |
| `k[W]^H` | Correct. Degree bound checked on random `q`; Hilbert series recomputed |
| Closed orbit of `f₀` | Correct [Lean] |
| MFK Cor. 1.2 for `H` (§2.4) | Correct |

### 2.4 The article

I checked every proof and found no false statement. All gaps listed in §3.6 are real. I add two small ones:
- l.170–178: the identity `ρ(t)·f = g⁻¹·(λ(t)·(g·f))` needs a left action, but l.146 suggests `f ∘ g`, a right action. The report's transposed convention fixes this.
- l.406: `P V^s ≠ ∅` needs one cubic with at most `A₁` points, which appears only later (l.411).

### 2.5 Names

All mathlib names in the report exist in v4.37.1 (`#check`), and the `IsAdicComplete` and `HenselianRing` instances for `k[[X,Y,Z]]` are found. The Tau Ceti names exist and their hypotheses fit. None is invented.

### 2.6 Milestones

The order is right once F3 is added. Low risk for M2 and M3 is fair; M2 is nearer 450 lines than 350 with the `GL₄` step. M4 as medium–high is fair, and F7 lowers it. M8 has no reliable estimate; part (b) and its statement are the largest unknown.

## 3. What was checked, and how

- Recompiled `Defs`, `Ax`, `Targets`, `Check`, `Comb`, `Incl`, `Poly`, `Chk2` against the project's mathlib; reran `chk.py` and `inv.py`. All results in §7 of the report reproduce. The Lean text in the report matches the files.
- New Lean files, all compiled: degenerate cases, transport, saturation, corrected targets. `sliceAct` and `hMat` in §4.3 are tested: the equivariance statement `slice_equivariant` is fully proved in the scratch file `Eqv.lean`.
- New script: Lemma F, the 35×35 matrix, the degree bound, the rank formula of F4.
- Read in extracted text: Hoskins 5.6, 5.9, 5.13, 6.11, 6.13; Kraft 4.3.1–4.3.4. The warning about Hoskins 6.13 is justified.

**Not checked.**
- MFK, Luna, Borel and Drézet were not opened.
- Only two Tau Ceti declarations were elaborated (`topologicalKrullDim_orbitBoundary_lt`, `exists_isClosed_orbit_subset_orbitClosure`); the others were read in the source.
- The proof sketch in §2.5 was read, not verified in full.
- The new target statements have `sorry` proofs. I checked their meaning by hand.
- Line estimates are judgement, not measurement.

Scratch files: `/private/tmp/claude-501/s/712311112617/scratchpad/audit` (temporary).

## 4. Corrected and additional Lean text

All of it compiles on top of the report's `Defs.lean` and `Targets.lean`. The three axioms need no change.

### 4.1 Transport (proved)

```lean
import Targets
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

/-- transport of the local equation under coordinate changes is definitional up to `subst_mul` -/
lemma localEq_smul (M : Matrix (Fin 4) (Fin 4) k) (g : SL(4, k)) (f : CubicForm k) :
    localEq M (g • f) = localEq (M * (g : Matrix (Fin 4) (Fin 4) k)) f := by
  simp only [localEq, smul_val, subst_mul, AlgHom.comp_apply]

lemma isTypeA_smul_mp (n : ℕ) (g : SL(4, k)) (f : CubicForm k) (p : Fin 4 → k)
    (H : IsTypeA n (g • f) p) : IsTypeA n f (p ᵥ* (g : Matrix (Fin 4) (Fin 4) k)) := by
  obtain ⟨M, hM, rfl, h⟩ := H
  refine ⟨M * (g : Matrix (Fin 4) (Fin 4) k), ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one]; exact hM
  · ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  · rw [← localEq_smul]; exact h

/-- Type `A_n` is transported by linear coordinate changes; no power series needed. -/
lemma isTypeA_smul (n : ℕ) (g : SL(4, k)) (f : CubicForm k) (p : Fin 4 → k) :
    IsTypeA n (g • f) p ↔ IsTypeA n f (p ᵥ* (g : Matrix (Fin 4) (Fin 4) k)) := by
  refine ⟨isTypeA_smul_mp n g f p, fun H => ?_⟩
  have h1 : IsTypeA n (g⁻¹ • (g • f)) (p ᵥ* (g : Matrix (Fin 4) (Fin 4) k)) := by
    rw [inv_smul_smul]; exact H
  have h2 := isTypeA_smul_mp n g⁻¹ (g • f) _ h1
  rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one] at h2
  exact h2

/-- chain rule: singular points move with the coordinates (needed in Theorem A, not listed) -/
lemma eval_subst (g : Matrix (Fin 4) (Fin 4) k) (p : Fin 4 → k) (f : MvPolynomial (Fin 4) k) :
    eval p (subst g f) = eval (p ᵥ* g) f := by
  have : (eval p).comp (subst g).toRingHom = eval (p ᵥ* g) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [subst]
    · intro j
      change eval p (subst g (X j)) = _
      simp [subst_X, Matrix.vecMul, dotProduct, mul_comm]
  exact congrArg (· f) (congrArg DFunLike.coe this)
end CubicGIT
#print axioms CubicGIT.isTypeA_smul
#print axioms CubicGIT.eval_subst
```

### 4.2 Optional smaller quotient axiom (F4; reduction proved)

```lean
import Defs
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

/-- MFK Thm 1.10 (d) only: the stable locus is saturated. -/
axiom mumford_saturation (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (f h : CubicForm k) : Stable f → Semistable h → GITEquiv f h → Stable h

/-- Same point of `Proj k[V]^G` along orbit closures (no limit needed). -/
theorem GITEquiv.of_inOrbitClosure {f h : CubicForm k} (hh : Semistable h)
    (hc : InOrbitClosure f h) : GITEquiv f h := by
  obtain ⟨e, Q, he, hQ, hQi, hQh⟩ := hh
  intro d P hP hPi
  refine ⟨fun h0 => hc d P hP fun g => by rw [hPi g f, h0], fun h0 => ?_⟩
  by_contra hne
  have key := hc (d * e) (C (evalAt Q f ^ d) * P ^ e - C (evalAt P f ^ e) * Q ^ d)
    (((hP.pow e).C_mul _).sub (by simpa [mul_comm] using (hQ.pow d).C_mul (evalAt P f ^ e)))
    (fun g => by
      have h1 := hPi g f; have h2 := hQi g f
      simp only [evalAt, map_sub, map_mul, map_pow, eval_C] at h1 h2 ⊢
      rw [h1, h2]; ring)
  simp only [evalAt, map_sub, map_mul, map_pow, eval_C] at key h0 hQh hne
  rw [h0, zero_pow he.ne', mul_zero, zero_sub, neg_eq_zero] at key
  exact mul_ne_zero (pow_ne_zero e hne) (pow_ne_zero d hQh) key

/-- The existence clause of the quotient axiom is not needed: saturation plus a statement about
strictly semistable `h` that is finite linear algebra (`rank gl₄·h ≤ 14` forces `h ~ f₀`). -/
theorem closedOrbit_of_rank [IsAlgClosed k] [CharZero k] (f₀ : CubicForm k)
    (hss : Semistable f₀) (hns : ¬ Stable f₀)
    (hrank : ∀ h : CubicForm k, Semistable h → ¬ Stable h → InOrbitClosure f₀ h → SameOrbit f₀ h) :
    ClosedOrbit f₀ := by
  intro h hs hc
  refine hrank h hs (fun hst => hns ?_) hc
  exact mumford_saturation k h f₀ hst hss
    fun d P a b => ((GITEquiv.of_inOrbitClosure hs hc) d P a b).symm
end CubicGIT
#print axioms CubicGIT.GITEquiv.of_inOrbitClosure
#print axioms CubicGIT.closedOrbit_of_rank
```

### 4.3 Targets for Theorems B and C

```lean
import Targets
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

/-! ### Theorem B, completed -/

/-- `f₀` has exactly the three singular points `e₁,e₂,e₃`, all of type `A₂`. -/
theorem thmB_f₀_sing [IsAlgClosed k] [CharZero k] :
    (∀ p : Fin 4 → k, SingularAt (f₀ : CubicForm k) p ↔
      ∃ (i : Fin 3) (c : k), c ≠ 0 ∧ p = c • Pi.single i.castSucc 1) ∧
    ∀ p : Fin 4 → k, SingularAt (f₀ : CubicForm k) p → IsTypeA 2 (f₀ : CubicForm k) p := sorry

/-- The fibre over `o`, with semistability a conclusion and not a hypothesis. -/
theorem thmB_fibre [IsAlgClosed k] [CharZero k] (h₀ : Semistable (f₀ : CubicForm k))
    (f : CubicForm k) (hf : f ≠ 0) :
    (∃ hs : Semistable f, Quotient.mk (gitSetoid k) ⟨f, hs⟩ = Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩) ↔
      (∀ p, SingularAt f p → IsTypeA 1 f p ∨ IsTypeA 2 f p) ∧ ∃ p, SingularAt f p ∧ IsTypeA 2 f p :=
  sorry

/-! ### Theorem C, elementary part -/

/-- `x_j ↦ a_j x_{σ j}` for `j < 3`, `w ↦ w`. -/
def hMat (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => k) (if i = Fin.last 3 then 1 else 0)
    (fun j' => if i = (σ j').castSucc then a j' else 0) j

/-- Lemma `stab`: the stabilizer of `[f₀]` in `PGL₄` is `T ⋊ S₃`. -/
theorem thmC_stab [IsAlgClosed k] [CharZero k] (g : Matrix (Fin 4) (Fin 4) k) (hg : IsUnit g.det) :
    (∃ c : k, c ≠ 0 ∧ subst g (f₀ : CubicForm k).1 = C c * (f₀ : CubicForm k).1) ↔
      ∃ (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), d ≠ 0 ∧ ∏ i, a i = 1 ∧
        g = d • hMat σ a := sorry

/-- Lemma `normal`: `V = gl₄·f₀ ⊕ W`. -/
theorem thmC_normal [CharZero k] :
    let T := Submodule.span k (Set.range fun ij : Fin 4 × Fin 4 =>
      (X ij.1 * pderiv ij.2 (f₀ : CubicForm k).1 : MvPolynomial (Fin 4) k))
    let W := Submodule.span k (Set.range fun s : Fin 3 ⊕ Fin 3 => (Sum.elim
      (fun i => X i.castSucc ^ 3) (fun i => X i.castSucc ^ 2 * X 3) s : MvPolynomial (Fin 4) k))
    Disjoint T W ∧ T ⊔ W = homogeneousSubmodule (Fin 4) k 3 := sorry

/-- The action of `hMat σ a` on `W = k⁶`. -/
def sliceAct (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) : Fin 3 ⊕ Fin 3 → k :=
  Sum.elim (fun i => a (σ.symm i) ^ 3 * s (.inl (σ.symm i)))
    (fun i => a (σ.symm i) ^ 2 * s (.inr (σ.symm i)))

/-- Polynomials on `W` invariant under `H = T ⋊ S₃`. -/
def HInvariant (P : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), ∏ i, a i = 1 →
    ∀ s, eval (sliceAct σ a s) P = eval s P

/-- `s : W → V` is `H`-equivariant. -/
theorem slice_equivariant (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1)
    (s : Fin 3 ⊕ Fin 3 → k) :
    subst (hMat σ a) (sliceForm (fun i => s (.inl i)) (fun i => s (.inr i))).1 =
      (sliceForm (fun i => sliceAct σ a s (.inl i)) (fun i => sliceAct σ a s (.inr i))).1 := sorry

/-- Prop. `slicestab` (a), (b). -/
theorem thmC_slicestab [IsAlgClosed k] [CharZero k] (s : Fin 3 ⊕ Fin 3 → k) :
    ((∀ i, (s (.inl i), s (.inr i)) ≠ (0, 0)) →
      (∀ s', (∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
          (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval s' P = 0) →
        ∃ σ a, ∏ i, a i = 1 ∧ s' = sliceAct σ a s) ∧
      {h : Equiv.Perm (Fin 3) × (Fin 3 → k) | ∏ i, h.2 i = 1 ∧ sliceAct h.1 h.2 s = s}.Finite) ∧
    ((∃ i, (s (.inl i), s (.inr i)) = (0, 0)) →
      ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
        (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval 0 P = 0) := sorry

/-- Prop. `sing` and Cor. `slicestable`, on one `H`-stable principal open neighbourhood of `0`. -/
theorem thmC_sing [IsAlgClosed k] [CharZero k] :
    ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant θ ∧ constantCoeff θ ≠ 0 ∧
      ∀ u v : Fin 3 → k, eval (Sum.elim u v) θ ≠ 0 →
        (∀ p, SingularAt (sliceForm u v) p ↔ ∃ (i : Fin 3) (τ c : k), c ≠ 0 ∧
          p = c • (Pi.single i.castSucc 1 + Pi.single 3 τ) ∧
          τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0) ∧
        (∀ i, (4 * v i ^ 3 + 27 * u i ^ 2 ≠ 0 →
            ¬ ∃ τ, τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0) ∧
          (4 * v i ^ 3 + 27 * u i ^ 2 = 0 →
            ∃! τ, τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0)) ∧
        (∀ i τ, τ ^ 3 + v i * τ + u i = 0 → 3 * τ ^ 2 + v i = 0 →
          ((u i, v i) ≠ (0, 0) →
            IsTypeA 1 (sliceForm u v) (Pi.single i.castSucc 1 + Pi.single 3 τ)) ∧
          ((u i, v i) = (0, 0) →
            IsTypeA 2 (sliceForm u v) (Pi.single i.castSucc 1 + Pi.single 3 τ))) ∧
        Semistable (sliceForm u v) ∧
        (Stable (sliceForm u v) ↔ ∀ i, (u i, v i) ≠ (0, 0)) := sorry

section Inv
variable (k)
/-- `![A, B, E₁, E₂]`; `X i = v_i ^ 3`, `Y i = u_i ^ 2`. -/
noncomputable def invGen : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) k :=
  let U : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) k := fun i => X (.inl i)
  let V : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) k := fun i => X (.inr i)
  ![V 0 * V 1 * V 2, U 0 * U 1 * U 2,
    U 0 ^ 2 * V 1 ^ 3 * V 2 ^ 3 + V 0 ^ 3 * U 1 ^ 2 * V 2 ^ 3 + V 0 ^ 3 * V 1 ^ 3 * U 2 ^ 2,
    V 0 ^ 3 * U 1 ^ 2 * U 2 ^ 2 + U 0 ^ 2 * V 1 ^ 3 * U 2 ^ 2 + U 0 ^ 2 * U 1 ^ 2 * V 2 ^ 3]

/-- Theorem `local`: `k[W]^H = k[A,B,E₁,E₂]` is a polynomial ring. -/
theorem thmC_invariants [IsAlgClosed k] [CharZero k] :
    AlgebraicIndependent k (invGen k) ∧
    ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant P ↔ P ∈ Algebra.adjoin k (Set.range (invGen k)) :=
  sorry

/-- Discriminant identity: actually proved. -/
theorem thmC_disc : ∏ i : Fin 3, (4 * X (.inr i) ^ 3 + 27 * X (.inl i) ^ 2) =
    64 * invGen k 0 ^ 3 + 432 * invGen k 2 + 2916 * invGen k 3 + 19683 * invGen k 1 ^ 2 := by
  simp [invGen, Fin.prod_univ_three]; ring
end Inv

/-! ### Theorem C, smoothness (needs Luna). `Mbar` near `o` as an affine chart `D₊(I)`. -/

/-- `𝒪(D₊(I)) = (k[V]^G[1/I])₀`, for `I` homogeneous of degree `d`. -/
noncomputable def chartRing (d : ℕ) (I : MvPolynomial Mon3 k) :
    Subalgebra k (Localization.Away I) :=
  Algebra.adjoin k {x | ∃ (n : ℕ) (P : MvPolynomial Mon3 k), P.IsHomogeneous (n * d) ∧
    IsInvariant P ∧ x * algebraMap _ _ I ^ n = algebraMap _ _ P}

/-- Evaluation at a form `f` with `I(f) ≠ 0`. -/
noncomputable def chartEval (d : ℕ) (I : MvPolynomial Mon3 k) (f : CubicForm k)
    (hI : evalAt I f ≠ 0) : chartRing d I →+* k :=
  (IsLocalization.Away.lift (S := Localization.Away I) I
    (g := eval fun m : Mon3 => f.1.coeff m.1) (isUnit_iff_ne_zero.mpr hI)).comp
    (chartRing d I).val.toRingHom

instance (d : ℕ) (I : MvPolynomial Mon3 k) (f : CubicForm k) (hI : evalAt I f ≠ 0) :
    (RingHom.ker (chartEval d I f hI)).IsPrime := RingHom.ker_isPrime _

/-- The local ring of `Mbar` at the point `π([f])`, computed in the chart `D₊(I)`. -/
abbrev LocalRingAt (d : ℕ) (I : MvPolynomial Mon3 k) (f : CubicForm k) (hI : evalAt I f ≠ 0) :=
  Localization.AtPrime (RingHom.ker (chartEval d I f hI))

/-- `Mbar` is smooth of dimension 4 at `o` (regular local ring; `k` is algebraically closed). -/
theorem thmC_smooth [IsAlgClosed k] [CharZero k] (d : ℕ) (hd : 0 < d) (I : MvPolynomial Mon3 k)
    (hI : I.IsHomogeneous d) (hinv : IsInvariant I) (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    IsRegularLocalRing (LocalRingAt d I f₀ h) ∧ ringKrullDim (LocalRingAt d I f₀ h) = 4 := sorry

/-- Ideal of the locus of singular surfaces in the chart. -/
noncomputable def singIdeal (d : ℕ) (I : MvPolynomial Mon3 k) : Ideal (chartRing d I) :=
  ⨅ (f : CubicForm k) (h : evalAt I f ≠ 0) (_ : ∃ p, SingularAt f p), RingHom.ker (chartEval d I f h)

/-- `R/J` is regular local of dimension `n`. -/
def RegularQuotient (R : Type*) [CommRing R] (J : Ideal R) (n : ℕ) : Prop :=
  IsRegularLocalRing (R ⧸ J) ∧ ringKrullDim (R ⧸ J) = n

/-- The locus of singular surfaces, reduced, is smooth of dimension 3 at `o`. -/
theorem thmC_disc_smooth [IsAlgClosed k] [CharZero k] (d : ℕ) (hd : 0 < d)
    (I : MvPolynomial Mon3 k) (hI : I.IsHomogeneous d) (hinv : IsInvariant I)
    (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    RegularQuotient (LocalRingAt d I f₀ h)
      ((singIdeal d I).map (algebraMap (chartRing d I) (LocalRingAt d I f₀ h))) 3 := sorry
end CubicGIT
#print axioms CubicGIT.thmC_disc
```

### 4.4 The étale slice, parts (a) and (c)

```lean
import CTargets
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

/-- Étale ring map (wrapper that fixes the ring instances). -/
def IsEtaleHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) : Prop := φ.Etale

/-- `F_{u,v}` for `s = (u,v)`. -/
noncomputable def sliceAt (s : Fin 3 ⊕ Fin 3 → k) : CubicForm k :=
  sliceForm (fun i => s (.inl i)) (fun i => s (.inr i))

variable (k) in
/-- `k[W]^H`. -/
def invAlg : Subalgebra k (MvPolynomial (Fin 3 ⊕ Fin 3) k) where
  carrier := {P | HInvariant P}
  mul_mem' := fun ha hb σ a h s => by rw [map_mul, map_mul, ha σ a h s, hb σ a h s]
  add_mem' := fun ha hb σ a h s => by rw [map_add, map_add, ha σ a h s, hb σ a h s]
  algebraMap_mem' := fun r σ a _ s => by simp

/-- Evaluation of `k[W]^H_θ` at a point with `θ(s) ≠ 0`. -/
noncomputable def invEval (θ : invAlg k) (s : Fin 3 ⊕ Fin 3 → k) (h : eval s θ.1 ≠ 0) :
    Localization.Away θ →+* k :=
  IsLocalization.Away.lift θ (g := (eval s).comp (invAlg k).val.toRingHom)
    (isUnit_iff_ne_zero.mpr h)

/-- The `H`-orbit of `s` is Zariski closed in `W`. -/
def HClosed (s : Fin 3 ⊕ Fin 3 → k) : Prop :=
  ∀ s', (∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
    (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval s' P = 0) →
    ∃ σ a, ∏ i, a i = 1 ∧ s' = sliceAct σ a s

/-- Thm. `explicitslice` (a) and (c), in the chart `D₊(I)` of `Mbar`. The map `ψ` is `s̄` on rings,
pinned down by its values at points. Part (b) (the fibre-product square) is NOT stated here. -/
theorem thmC_slice_ac [IsAlgClosed k] [CharZero k] (d : ℕ) (hd : 0 < d) (I : MvPolynomial Mon3 k)
    (hI : I.IsHomogeneous d) (hinv : IsInvariant I) (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    ∃ θ : invAlg k, constantCoeff θ.1 ≠ 0 ∧
      ∃ hne : ∀ s, eval s θ.1 ≠ 0 → evalAt I (sliceAt s) ≠ 0,
      (∃ ψ : chartRing d I →+* Localization.Away θ, IsEtaleHom (A := chartRing d I) (B := Localization.Away θ) ψ ∧
        ∀ s (hs : eval s θ.1 ≠ 0), (invEval θ s hs).comp ψ = chartEval d I (sliceAt s) (hne s hs)) ∧
      ∀ s, eval s θ.1 ≠ 0 →
        (∀ g : Matrix (Fin 4) (Fin 4) k, IsUnit g.det →
          ((∃ c : k, c ≠ 0 ∧ subst g (sliceAt s).1 = C c * (sliceAt s).1) ↔
            ∃ (e : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), e ≠ 0 ∧ ∏ i, a i = 1 ∧
              sliceAct σ a s = s ∧ g = e • hMat σ a)) ∧
        (ClosedOrbit (sliceAt s) ↔ HClosed s) := sorry
end CubicGIT
```
