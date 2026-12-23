import GITCubicSurfaces.Defs.Stability

/-!
# Orbits and orbit closures

Blueprint items M0.4, M0.5 and M0.7. No project axiom is used.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

lemma smul_smul_form (g : SL(4, k)) (c : k) (f : CubicForm k) : g • (c • f) = c • (g • f) :=
  Subtype.ext (by simp [smul_val])

lemma evalAt_smul {d : ℕ} {P : MvPolynomial Mon3 k} (hP : P.IsHomogeneous d) (c : k)
    (f : CubicForm k) : evalAt P (c • f) = c ^ d * evalAt P f := by
  have h := hP.eval_smul c (fun m : Mon3 => f.1.coeff m.1)
  have e : (fun m : Mon3 => (c • f).1.coeff m.1) = c • fun m : Mon3 => f.1.coeff m.1 := by
    funext m; simp
  rw [evalAt, e, h]; rfl

lemma SameOrbit.symm {f h : CubicForm k} (H : SameOrbit f h) : SameOrbit h f := by
  obtain ⟨g, c, rfl⟩ := H
  refine ⟨g⁻¹, c⁻¹, ?_⟩
  change f = ((c⁻¹ : kˣ) : k) • g⁻¹ • ((c : k) • g • f)
  rw [smul_smul_form, inv_smul_smul, smul_smul]; simp

lemma SameOrbit.trans {f h q : CubicForm k} (H : SameOrbit f h) (H' : SameOrbit h q) :
    SameOrbit f q := by
  obtain ⟨g, c, rfl⟩ := H
  obtain ⟨g', c', rfl⟩ := H'
  refine ⟨g' * g, c' * c, ?_⟩
  change (c' : k) • g' • ((c : k) • g • f) = ((c' * c : kˣ) : k) • (g' * g) • f
  rw [smul_smul_form, smul_smul, Units.val_mul, ← mul_smul g' g f]

/-- closure of an orbit only depends on the orbit -/
lemma InOrbitClosure.of_sameOrbit {f f' h : CubicForm k} (H : SameOrbit f f')
    (hc : InOrbitClosure f h) : InOrbitClosure f' h := by
  intro d P hP hv
  refine hc d P hP fun g => ?_
  obtain ⟨g₀, c, rfl⟩ := H
  have := hv (g * g₀⁻¹)
  change evalAt P ((g * g₀⁻¹) • ((c : k) • g₀ • f)) = 0 at this
  rw [smul_smul_form, ← mul_smul, inv_mul_cancel_right, evalAt_smul hP] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ c.ne_zero)

lemma ClosedOrbit.of_sameOrbit {f f' : CubicForm k} (H : SameOrbit f f') (hc : ClosedOrbit f) :
    ClosedOrbit f' := fun h hs hcl => H.symm.trans (hc h hs (hcl.of_sameOrbit H.symm))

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

/-! ### Invariance under `SameOrbit` (M0.5) -/

lemma evalAt_of_sameOrbit {d : ℕ} {P : MvPolynomial Mon3 k} (hP : P.IsHomogeneous d)
    (hinv : IsInvariant P) {f h : CubicForm k} (H : SameOrbit f h) :
    ∃ c : kˣ, evalAt P h = (c : k) ^ d * evalAt P f := by
  obtain ⟨g, c, rfl⟩ := H
  refine ⟨c, ?_⟩
  change evalAt P ((c : k) • g • f) = _
  rw [evalAt_smul hP, hinv g f]

lemma GITEquiv.of_sameOrbit {f h : CubicForm k} (H : SameOrbit f h) : GITEquiv f h := by
  intro d P hP hinv
  obtain ⟨c, hc⟩ := evalAt_of_sameOrbit hP hinv H
  rw [hc, mul_eq_zero, or_iff_right (pow_ne_zero d c.ne_zero)]

lemma GITEquiv.symm {f h : CubicForm k} (H : GITEquiv f h) : GITEquiv h f :=
  fun d P hP hinv => (H d P hP hinv).symm

lemma GITEquiv.trans {f h q : CubicForm k} (H : GITEquiv f h) (H' : GITEquiv h q) :
    GITEquiv f q := fun d P hP hinv => (H d P hP hinv).trans (H' d P hP hinv)

lemma Semistable.of_sameOrbit {f h : CubicForm k} (H : SameOrbit f h) (hf : Semistable f) :
    Semistable h := by
  obtain ⟨d, P, hd, hP, hinv, hne⟩ := hf
  exact ⟨d, P, hd, hP, hinv, fun h0 => hne ((GITEquiv.of_sameOrbit H d P hP hinv).mpr h0)⟩

lemma semistable_congr {f h : CubicForm k} (H : SameOrbit f h) : Semistable f ↔ Semistable h :=
  ⟨.of_sameOrbit H, .of_sameOrbit H.symm⟩

lemma projStab_finite_of_sameOrbit {f h : CubicForm k} (H : SameOrbit f h)
    (hf : (projStab f).Finite) : (projStab h).Finite := by
  obtain ⟨g, c, rfl⟩ := H
  refine (hf.image fun x => g * x * g⁻¹).subset ?_
  rintro x ⟨c', hx⟩
  refine ⟨g⁻¹ * x * g, ⟨c', ?_⟩, by group⟩
  change x • ((c : k) • g • f) = (c' : k) • (c : k) • g • f at hx
  change (g⁻¹ * x * g) • f = (c' : k) • f
  rw [smul_smul_form, smul_comm (c' : k) (c : k)] at hx
  have hx' := smul_right_injective _ c.ne_zero hx
  rw [mul_smul, mul_smul, hx', smul_smul_form, inv_smul_smul]

lemma Stable.of_sameOrbit {f h : CubicForm k} (H : SameOrbit f h) (hf : Stable f) : Stable h :=
  ⟨⟨hf.1.1.of_sameOrbit H, hf.1.2.of_sameOrbit H⟩, projStab_finite_of_sameOrbit H hf.2⟩

lemma stable_congr {f h : CubicForm k} (H : SameOrbit f h) : Stable f ↔ Stable h :=
  ⟨.of_sameOrbit H, .of_sameOrbit H.symm⟩

/-- The zero form is not semistable. -/
lemma not_semistable_zero : ¬ Semistable (0 : CubicForm k) := by
  rintro ⟨d, P, hd, hP, -, h⟩
  apply h
  have := hP.eval_smul (0 : k) (0 : Mon3 → k)
  have e : (fun m : Mon3 => (0 : CubicForm k).1.coeff m.1) = 0 := by funext m; simp
  rw [evalAt, e]; simpa [zero_pow hd.ne'] using this

end CubicGIT
