import GITCubicSurfaces.Singular.Negative

/-!
# Theorem A: stability in terms of singularities

Blueprint M5 (article Theorem `geometric`). A cubic surface is stable iff all its singular points
are of type `A₁`, and semistable iff they are all of type `A₁` or `A₂`.
Uses the axiom `hilbert_mumford` and no other project axiom.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- If `f` becomes `w Q + c` in the coordinates `M`, then the last row of `M` is a singular point. -/
lemma singularAt_of_cone {f : CubicForm k} {M : Matrix (Fin 4) (Fin 4) k} (hM : M.det ≠ 0)
    {Q c : MvPolynomial (Fin 3) k} (h : IsCone (subst M f.1) Q c) : SingularAt f (M 3) := by
  have h1 : SingularAt ⟨subst M f.1, subst_mem M f.2⟩ e3 := IsCone.singularAt h
  have h2 := singularAt_of_subst (f := f) hM rfl h1
  rwa [Matrix.single_one_vecMul] at h2

/-- A form in `N₁` up to coordinates has a singular point that is not of type `A₁`. -/
lemma exists_singular_of_N1 [CharZero k] {f : CubicForm k} (h : UpToCoords N1 f) :
    ∃ p, SingularAt f p ∧ ¬ IsTypeA 1 f p := by
  obtain ⟨M, hM, hs⟩ := h
  obtain ⟨Q, c, hc, hQ⟩ := exists_cone_N1 (subst_mem M f.2) hs
  refine ⟨M 3, singularAt_of_cone hM hc, ?_⟩
  obtain ⟨a, b, c', d, e, g, hq⟩ := exists_qf hc.hQ
  have q1 := hQ ![0, 1, 0] rfl
  have q2 := hQ ![0, 0, 1] rfl
  have q3 := hQ ![0, 1, 1] rfl
  rw [hq] at q1 q2 q3
  simp [qf] at q1 q2 q3
  subst q1; subst q2
  have hg : g = 0 := by simpa using q3
  subst hg
  by_cases hde : d = 0 ∧ e = 0
  · obtain ⟨rfl, rfl⟩ := hde
    refine not_isTypeA_one hM hc (a := ![0, 1, 0]) (fun h0 => one_ne_zero (congrFun h0 1))
      (fun v => ?_)
    rw [hq, hq]; simp [qf]
  · refine not_isTypeA_one hM hc (a := ![0, -e, d]) (fun h0 => hde ?_) (fun v => ?_)
    · exact ⟨congrFun h0 2, neg_eq_zero.mp (congrFun h0 1)⟩
    · rw [hq, hq]
      simp only [qf, Pi.add_apply, Matrix.cons_val]; ring

/-- A form in `U₃` up to coordinates has a singular point that is neither `A₁` nor `A₂`. -/
lemma exists_singular_of_U3 [IsAlgClosed k] [CharZero k] {f : CubicForm k} (h : UpToCoords U3 f) :
    ∃ p, SingularAt f p ∧ ¬ (IsTypeA 1 f p ∨ IsTypeA 2 f p) := by
  obtain ⟨M, hM, hs⟩ := h
  obtain ⟨Q, c, hc, hQ, hc0⟩ := exists_cone_U3 (subst_mem M f.2) hs
  obtain ⟨L, hL, hL2, hn⟩ := quad_normal_two hc.hQ hQ
  have hM' : (ext3 L * M).det ≠ 0 := by
    rw [Matrix.det_mul, det_ext3]; exact mul_ne_zero hL hM
  have h' : IsCone (subst (ext3 L * M) f.1) (lin3 L Q) (lin3 L c) := by
    rw [subst_mul]; exact hc.subst_ext3 L
  have hc0' : eval ![0, 0, 1] (lin3 L c) = 0 := by
    have e : (![0, 0, 1] : Fin 3 → k) = Pi.single 2 1 := by funext i; fin_cases i <;> rfl
    rw [eval_lin3, e, Matrix.single_one_vecMul]
    change eval (L 2) c = 0
    rw [hL2, hc0]
  refine ⟨(ext3 L * M) 3, singularAt_of_cone hM' h', ?_⟩
  rcases hn with hn | ⟨a, hn⟩
  · rw [hn] at h'
    exact not_or.mpr ⟨not_isTypeA_one hM' h' (a := ![0, 0, 1])
      (fun h0 => one_ne_zero (congrFun h0 2)) (fun v => by simp [Matrix.vecHead, Matrix.vecTail]),
      not_isTypeA_two hM' h' hc0'⟩
  · rw [hn] at h'
    exact not_or.mpr ⟨not_isTypeA_of_rank_one le_rfl hM' h',
      not_isTypeA_of_rank_one one_le_two hM' h'⟩

/-- **Theorem A**, first part: `f` is stable iff every singular point is of type `A₁`. -/
theorem stable_iff_singular [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    Stable f ↔ ∀ p, SingularAt f p → IsTypeA 1 f p := by
  constructor
  · intro hs p hp
    by_contra hA
    obtain ⟨M, hM, rfl, Q, c, hc, hn⟩ := hp.exists_chart
    rcases hn with rfl | hn
    · exact hA (isTypeA_one hM hc)
    · exact (not_stable_iff_N1 f hf).mpr ⟨M, hM, hc.suppIn_N1 hn⟩ hs
  · intro H
    by_contra hs
    obtain ⟨p, hp, hA⟩ := exists_singular_of_N1 ((not_stable_iff_N1 f hf).mp hs)
    exact hA (H p hp)

/-- **Theorem A**, second part: `f` is semistable iff every singular point is of type `A₁` or
`A₂`. -/
theorem semistable_iff_singular [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    Semistable f ↔ ∀ p, SingularAt f p → IsTypeA 1 f p ∨ IsTypeA 2 f p := by
  constructor
  · intro hs p hp
    by_contra hA
    obtain ⟨M, hM, rfl, Q, c, hc, hn⟩ := hp.exists_chart
    rcases hn with rfl | rfl | ⟨a, rfl⟩
    · exact hA (Or.inl (isTypeA_one hM hc))
    · by_cases h0 : eval ![0, 0, 1] c = 0
      · exact ((semistable_iff f hf).mp hs).2.2 ⟨M, hM, hc.suppIn_U3 h0⟩
      · exact hA (Or.inr (isTypeA_two hM hc h0))
    · exact ((semistable_iff f hf).mp hs).2.1 ⟨M, hM, hc.suppIn_U2⟩
  · intro H
    by_contra hs
    obtain ⟨p, hp, hA⟩ := exists_singular_of_U3 ((not_semistable_iff_U3 f hf).mp hs)
    exact hA (H p hp)

/-- **Theorem A** (article Theorem `geometric`). -/
theorem thmA [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    (Stable f ↔ ∀ p, SingularAt f p → IsTypeA 1 f p) ∧
    (Semistable f ↔ ∀ p, SingularAt f p → IsTypeA 1 f p ∨ IsTypeA 2 f p) :=
  ⟨stable_iff_singular f hf, semistable_iff_singular f hf⟩

/-- Smooth cubic surfaces are stable. -/
theorem stable_of_smooth [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0)
    (h : ∀ p, ¬ SingularAt f p) : Stable f :=
  (stable_iff_singular f hf).mpr fun p hp => absurd hp (h p)

end CubicGIT
