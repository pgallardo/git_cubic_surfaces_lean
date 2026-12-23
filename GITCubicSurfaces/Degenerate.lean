import GITCubicSurfaces.TheoremA

/-!
# Strictly semistable forms degenerate to `f₀ = xyz + w³`

Blueprint item M6.1 (article Proposition `degenerate`). Uses the axiom `hilbert_mumford`.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- A sum of a form of weight `0` and terms of positive weight tends to the former. -/
lemma hasLimit_diag_of_add (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0) {f h : CubicForm k}
    {R : MvPolynomial (Fin 4) k} (hf : f.1 = h.1 + R)
    (hh : ∀ m : Mon3, h.1.coeff m.1 ≠ 0 → weight r m = 0)
    (hR : ∀ m : Mon3, R.coeff m.1 ≠ 0 → 0 < weight r m) : HasLimit (diagPS r hr) f h := by
  have hc : ∀ m : Mon3, f.1.coeff m.1 = h.1.coeff m.1 + R.coeff m.1 := fun m => by
    rw [hf, AddMonoidAlgebra.coeff_add, add_apply]
  refine ⟨fun m => Polynomial.C (h.1.coeff m.1) +
    Polynomial.C (R.coeff m.1) * Polynomial.X ^ (weight r m).toNat, fun t m => ?_, fun m => ?_⟩
  · rw [coeff_diagPS_smul, hc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    by_cases h1 : R.coeff m.1 = 0
    · by_cases h2 : h.1.coeff m.1 = 0
      · rw [h1, h2]; ring
      · rw [h1, hh m h2, zpow_zero, Units.val_one]; ring
    · have hpos := hR m h1
      have h2 : h.1.coeff m.1 = 0 := by
        by_contra h2
        exact hpos.ne' (hh m h2)
      have h3 : t ^ weight r m = t ^ (weight r m).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]
      rw [h2, h3, Units.val_pow_eq_pow_val]; ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    by_cases h1 : R.coeff m.1 = 0
    · rw [h1]; ring
    · have := hR m h1
      rw [zero_pow (by omega)]; ring

lemma inOrbitClosure_of_hasLimit [Infinite k] {f h : CubicForm k} {ρ : OnePS k}
    (H : HasLimit ρ f h) : InOrbitClosure f h :=
  fun _ P _ hv => evalAt_limit H P 0 fun _ => hv _

/-- A strictly semistable form is `w x y + c(x,y,z)` in suitable coordinates, where `c` has a
nonzero `z³` term. -/
lemma exists_normal_strict [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hs : Semistable f)
    (hn : ¬ Stable f) : ∃ M : Matrix (Fin 4) (Fin 4) k, M.det ≠ 0 ∧ ∃ c,
      IsCone (subst M f.1) (X 0 * X 1) c ∧ eval ![0, 0, 1] c ≠ 0 := by
  have hf : f ≠ 0 := by rintro rfl; exact not_semistable_zero hs
  rw [stable_iff_singular f hf] at hn
  push Not at hn
  obtain ⟨p, hp, hA⟩ := hn
  obtain ⟨M, hM, rfl, Q, c, hc, rfl | rfl | ⟨a, rfl⟩⟩ := hp.exists_chart
  · exact absurd (isTypeA_one hM hc) hA
  · exact ⟨M, hM, c, hc, fun h0 => ((semistable_iff f hf).mp hs).2.2 ⟨M, hM, hc.suppIn_U3 h0⟩⟩
  · exact absurd ⟨M, hM, hc.suppIn_U2⟩ ((semistable_iff f hf).mp hs).2.1

/-- **Article Proposition `degenerate`.** The orbit closure of a strictly semistable form contains
`f₀ = xyz + w³`. -/
theorem degenerate [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hs : Semistable f)
    (hn : ¬ Stable f) : InOrbitClosure f (f₀ : CubicForm k) := by
  obtain ⟨M, hM, c, hc, he⟩ := exists_normal_strict f hs hn
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (eval ![0, 0, 1] c)⁻¹ three_pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero] at hr
    exact inv_ne_zero he hr.symm
  -- exchange `z` and `w`, and rescale
  let P : Matrix (Fin 4) (Fin 4) k := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, r, 0]
  have hP : P.det ≠ 0 := by
    have : P.det = -r := by
      simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    rw [this]; exact neg_ne_zero.mpr hr0
  have hX0 : subst P (X 0) = X 0 := by simp [subst_X, P, Fin.sum_univ_four]
  have hX1 : subst P (X 1) = X 1 := by simp [subst_X, P, Fin.sum_univ_four]
  have hX3 : subst P (X 3) = X 2 := by simp [subst_X, P, Fin.sum_univ_four]
  let c' := subst P (rename Fin.castSucc c)
  let h : CubicForm k := ⟨subst (P * M) f.1, subst_mem _ f.2⟩
  have hh : h.1 = X 0 * X 1 * X 2 + c' := by
    change subst (P * M) f.1 = _
    rw [subst_mul, AlgHom.comp_apply, hc.eq, map_add, map_mul, map_mul, map_mul, rename_X, rename_X]
    change subst P (X 3) * (subst P (X 0) * subst P (X 1)) + c' = _
    rw [hX0, hX1, hX3]; ring
  have horb : SameOrbit f h := sameOrbit_of_subst (P * M)
    (by rw [Matrix.det_mul]; exact mul_ne_zero hP hM) 1 one_ne_zero (by rw [C_1, one_mul])
  have hc'3 : c'.IsHomogeneous 3 := subst_mem P hc.homog
  have hcoef : c'.coeff (Finsupp.single 3 3) = 1 := by
    rw [← eval_single hc'3, eval_subst, Matrix.single_one_vecMul, eval_rename]
    have : P.row 3 ∘ Fin.castSucc = r • ![0, 0, 1] := by
      funext i; fin_cases i <;> simp [P]
    rw [this, hc.hc.eval_smul, hr]
    simp [he]
  -- `c'` does not involve `z`
  have hc'2 : Supp (fun m => m 2 = 0) c' := by
    have e : c' = rename ![0, 1, 3] (lin3 (Matrix.diagonal ![1, 1, r]) c) := by
      change ((subst P).comp (rename Fin.castSucc)) c = ((rename ![0, 1, 3]).comp
        (lin3 (Matrix.diagonal ![1, 1, r]))) c
      congr 1
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, rename_X, subst_X, lin3_X, Fin.sum_univ_four,
        Fin.sum_univ_three]
      fin_cases j <;> simp [P, Matrix.diagonal]
    intro m hm
    rw [e] at hm
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ hm
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨i, hi⟩
    fin_cases i <;> simp at hi
  have hlim : HasLimit (diagPS ![1, 1, -2, 0] (by decide)) h (f₀ : CubicForm k) := by
    refine hasLimit_diag_of_add _ _ (R := c' - X 3 ^ 3) (by rw [hh]; simp only [f₀]; ring) ?_ ?_
    · have hs0 : Supp (fun m : Fin 4 →₀ ℕ => (m 0 : ℤ) + m 1 - 2 * m 2 = 0) (f₀ : CubicForm k).1 := by
        refine Supp.add ?_ ?_
        · refine Supp.mul (Supp.mul (supp_X 0) (supp_X 1) (R := fun m =>
            m = Finsupp.single 0 1 + Finsupp.single 1 1) (by rintro _ _ rfl rfl; rfl)) (supp_X 2) ?_
          rintro _ _ rfl rfl; simp
        · intro m hm
          classical
          rw [coeff_X_pow] at hm
          have : m = Finsupp.single 3 3 := by
            by_contra hne; exact hm (ite_eq_right hne)
          rw [this]; simp
      intro m hm
      have := hs0 m.1 hm
      simp only [weight, Fin.sum_univ_four, Matrix.cons_val]; linarith
    · intro m hm
      have h1 : (c' - X 3 ^ 3).coeff m.1 = c'.coeff m.1 - (X 3 ^ 3 : MvPolynomial (Fin 4) k).coeff m.1 := by
        simp
      classical
      rw [h1, coeff_X_pow] at hm
      have hne : m.1 ≠ Finsupp.single 3 3 := by
        intro e; rw [e, hcoef] at hm; simp at hm
      rw [ite_eq_right hne, sub_zero] at hm
      have h2 := hc'2 m.1 hm
      have h3 := mon3_sum m
      have h4 : m.1 3 ≠ 3 := fun h0 => hne (eq_single_of_fin4 fun j => by
        fin_cases j <;> simp <;> omega)
      simp only [weight, Fin.sum_univ_four, Matrix.cons_val, h2]
      push_cast; omega
  exact (inOrbitClosure_of_hasLimit hlim).of_sameOrbit horb.symm

end CubicGIT
