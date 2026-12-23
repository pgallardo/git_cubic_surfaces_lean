import GITCubicSurfaces.ClosedOrbit
import GITCubicSurfaces.Degenerate

/-!
# Theorem B: the boundary of the quotient

Blueprint M6 (article Theorem `polystable` and Corollary `boundary`). Up to coordinates,
`f₀ = xyz + w³` is the only polystable form that is not stable, and its image is the only point of
`Mbar` that does not come from a stable form.
Uses the axioms `hilbert_mumford` and `mumford_quotient`.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-! ### The singular points of `f₀` (M6.2) -/

lemma f₀_cone {M : Matrix (Fin 4) (Fin 4) k} (h : subst M (f₀ : CubicForm k).1 =
    X 3 * (X 0 * X 1) + X 2 ^ 3) : IsCone (subst M (f₀ : CubicForm k).1) (X 0 * X 1) (X 2 ^ 3) :=
  ⟨(isHomogeneous_X k 0).mul (isHomogeneous_X k 1), by simpa using (isHomogeneous_X k (2 : Fin 3)).pow 3,
    by rw [h]; simp only [map_mul, map_pow, rename_X]; rfl⟩

/-- Charts of `f₀` at the points `c e_i`, `i = 0, 1, 2`. -/
lemma f₀_chart (i : Fin 3) {c : k} (hc : c ≠ 0) : ∃ M : Matrix (Fin 4) (Fin 4) k, M.det ≠ 0 ∧
    M 3 = c • Pi.single i.castSucc 1 ∧ IsCone (subst M (f₀ : CubicForm k).1) (X 0 * X 1) (X 2 ^ 3) := by
  have hC : (C c : MvPolynomial (Fin 4) k) * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  fin_cases i
  · refine ⟨!![0, c⁻¹, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; c, 0, 0, 0], ?_, ?_, f₀_cone ?_⟩
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hc]
    · funext j; fin_cases j <;> simp
    · simp only [f₀, map_add, map_mul, map_pow, subst_X, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, C_0, C_1]
      linear_combination (X 3 * X 0 * X 1) * hC
  · refine ⟨!![c⁻¹, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, c, 0, 0], ?_, ?_, f₀_cone ?_⟩
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hc]
    · funext j; fin_cases j <;> simp
    · simp only [f₀, map_add, map_mul, map_pow, subst_X, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, C_0, C_1]
      linear_combination (X 3 * X 0 * X 1) * hC
  · refine ⟨!![c⁻¹, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, c, 0], ?_, ?_, f₀_cone ?_⟩
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hc]
    · funext j; fin_cases j <;> simp
    · simp only [f₀, map_add, map_mul, map_pow, subst_X, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, C_0, C_1]
      linear_combination (X 3 * X 0 * X 1) * hC

lemma f₀_singular_iff [CharZero k] (p : Fin 4 → k) : SingularAt (f₀ : CubicForm k) p ↔
    ∃ (i : Fin 3) (c : k), c ≠ 0 ∧ p = c • Pi.single i.castSucc 1 := by
  constructor
  · rintro ⟨hp, -, h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [f₀, pderiv_X] at h0 h1 h2 h3
    by_cases p0 : p 0 = 0
    · by_cases p1 : p 1 = 0
      · have p2 : p 2 ≠ 0 := fun p2 => hp (by funext j; fin_cases j <;> assumption)
        exact ⟨2, p 2, p2, by funext j; fin_cases j <;> simp [p0, p1, h3]⟩
      · have p2 : p 2 = 0 := by tauto
        exact ⟨1, p 1, p1, by funext j; fin_cases j <;> simp [p0, p2, h3]⟩
    · have p1 : p 1 = 0 := by tauto
      have p2 : p 2 = 0 := by tauto
      exact ⟨0, p 0, p0, by funext j; fin_cases j <;> simp [p1, p2, h3]⟩
  · rintro ⟨i, c, hc, rfl⟩
    obtain ⟨M, hM, h3, hcone⟩ := f₀_chart i hc
    rw [← h3]; exact singularAt_of_cone hM hcone

/-- `f₀` has exactly the three singular points `e₁, e₂, e₃`, all of type `A₂`. -/
theorem thmB_f₀_sing [IsAlgClosed k] [CharZero k] :
    (∀ p : Fin 4 → k, SingularAt (f₀ : CubicForm k) p ↔
      ∃ (i : Fin 3) (c : k), c ≠ 0 ∧ p = c • Pi.single i.castSucc 1) ∧
    ∀ p : Fin 4 → k, SingularAt (f₀ : CubicForm k) p → IsTypeA 2 (f₀ : CubicForm k) p := by
  refine ⟨f₀_singular_iff, fun p hp => ?_⟩
  obtain ⟨i, c, hc, rfl⟩ := (f₀_singular_iff p).mp hp
  obtain ⟨M, hM, h3, hcone⟩ := f₀_chart i hc
  rw [← h3]; exact isTypeA_two hM hcone (by simp)

/-! ### Theorem B -/

lemma f₀_ne_zero : (f₀ : CubicForm k) ≠ 0 := by
  intro h
  have := congrArg (fun f : CubicForm k => eval (Pi.single 3 1) f.1) h
  simp [f₀] at this

theorem f₀_semistable [IsAlgClosed k] [CharZero k] : Semistable (f₀ : CubicForm k) :=
  (semistable_iff_singular f₀ f₀_ne_zero).mpr fun p hp => Or.inr (thmB_f₀_sing.2 p hp)

theorem f₀_not_stable [IsAlgClosed k] [CharZero k] : ¬ Stable (f₀ : CubicForm k) := by
  intro hs
  have hp : SingularAt (f₀ : CubicForm k) ((1 : k) • Pi.single (Fin.castSucc 0) 1) :=
    (f₀_singular_iff _).mpr ⟨0, 1, one_ne_zero, rfl⟩
  exact not_isTypeA_two_of_one hp ((stable_iff_singular f₀ f₀_ne_zero).mp hs _ hp)
    (thmB_f₀_sing.2 _ hp)

theorem f₀_closedOrbit [IsAlgClosed k] [CharZero k] : ClosedOrbit (f₀ : CubicForm k) :=
  closedOrbit_of_degenerate f₀ f₀_semistable f₀_not_stable degenerate

/-- **Theorem B, orbit form** (article Theorem `polystable`). -/
theorem thmB_orbit [IsAlgClosed k] [CharZero k] :
    Polystable (f₀ : CubicForm k) ∧ ¬ Stable (f₀ : CubicForm k) ∧
    ∀ f : CubicForm k, Polystable f → ¬ Stable f → SameOrbit f₀ f :=
  ⟨⟨f₀_semistable, f₀_closedOrbit⟩, f₀_not_stable, fun f hf hn =>
    (hf.2 f₀ f₀_semistable (degenerate f hf.1 hn)).symm⟩

/-- A semistable form lies over the image of `f₀` iff it is not stable. -/
lemma gitEquiv_f₀_iff [IsAlgClosed k] [CharZero k] {f : CubicForm k} (hf : Semistable f) :
    GITEquiv f f₀ ↔ ¬ Stable f :=
  ⟨fun h hs => f₀_not_stable ((mumford_quotient k).2 f f₀ hs f₀_semistable h),
    fun hn => GITEquiv.of_inOrbitClosure f₀_semistable (degenerate f hf hn)⟩

/-- A semistable form is not stable iff it has a singular point of type `A₂`. -/
lemma not_stable_iff_A2 [IsAlgClosed k] [CharZero k] {f : CubicForm k} (hf : Semistable f) :
    ¬ Stable f ↔ ∃ p, SingularAt f p ∧ IsTypeA 2 f p := by
  have h0 : f ≠ 0 := by rintro rfl; exact not_semistable_zero hf
  rw [stable_iff_singular f h0]
  constructor
  · intro h
    push Not at h
    obtain ⟨p, hp, h1⟩ := h
    exact ⟨p, hp, ((semistable_iff_singular f h0).mp hf p hp).resolve_left h1⟩
  · rintro ⟨p, hp, h2⟩ h
    exact not_isTypeA_two_of_one hp (h p hp) h2

lemma mk_eq_iff {f h : CubicForm k} (hf : Semistable f) (hh : Semistable h) :
    Quotient.mk (gitSetoid k) ⟨f, hf⟩ = Quotient.mk (gitSetoid k) ⟨h, hh⟩ ↔ GITEquiv f h :=
  Quotient.eq (r := gitSetoid k)

/-- **Theorem B, boundary** (article Corollary `boundary`). -/
theorem thmB_boundary [IsAlgClosed k] [CharZero k] (h₀ : Semistable (f₀ : CubicForm k)) :
    {q : Mbar k | ∀ f, Quotient.mk (gitSetoid k) f = q → ¬ Stable f.1} =
      {Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩} ∧
    ∀ f : CubicForm k, ∀ hf : Semistable f,
      (Quotient.mk (gitSetoid k) ⟨f, hf⟩ = Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩ ↔
        ∃ p, SingularAt f p ∧ IsTypeA 2 f p) := by
  constructor
  · ext q
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro H
      obtain ⟨⟨f, hf⟩, rfl⟩ := Quotient.exists_rep q
      exact (mk_eq_iff hf h₀).mpr ((gitEquiv_f₀_iff hf).mpr (H ⟨f, hf⟩ rfl))
    · rintro rfl ⟨f, hf⟩ h
      exact (gitEquiv_f₀_iff hf).mp ((mk_eq_iff hf h₀).mp h)
  · intro f hf
    rw [mk_eq_iff, gitEquiv_f₀_iff hf, not_stable_iff_A2 hf]

/-- **Theorem B, the fibre over the boundary point.** -/
theorem thmB_fibre [IsAlgClosed k] [CharZero k] (h₀ : Semistable (f₀ : CubicForm k))
    (f : CubicForm k) (hf : f ≠ 0) :
    (∃ hs : Semistable f, Quotient.mk (gitSetoid k) ⟨f, hs⟩ = Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩) ↔
      (∀ p, SingularAt f p → IsTypeA 1 f p ∨ IsTypeA 2 f p) ∧
        ∃ p, SingularAt f p ∧ IsTypeA 2 f p := by
  rw [← semistable_iff_singular f hf]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, ((thmB_boundary h₀).2 f hs).mp h⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, ((thmB_boundary h₀).2 f hs).mpr h⟩

end CubicGIT
