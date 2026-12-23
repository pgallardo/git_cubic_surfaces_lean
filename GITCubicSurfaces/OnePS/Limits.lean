import GITCubicSurfaces.Limits
import GITCubicSurfaces.OnePS.Diagonal

/-!
# Limits under diagonal one-parameter subgroups, and scalars

Blueprint items M2.2 and M2.3. No project axiom is used.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- The weight `⟨m, r⟩` of a cubic monomial. -/
def weight (r : Fin 4 → ℤ) (m : Mon3) : ℤ := ∑ i, (m.1 i : ℤ) * r i

/-- A diagonal substitution multiplies the coefficient of `x^a` by `∏ dᵢ^{aᵢ}`. -/
lemma coeff_subst_diagonal (d : Fin 4 → k) (f : MvPolynomial (Fin 4) k) (a : Fin 4 →₀ ℕ) :
    (subst (Matrix.diagonal d) f).coeff a = (∏ i, d i ^ a i) * f.coeff a := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    have h : subst (Matrix.diagonal d) (monomial u c) = monomial u ((∏ i, d i ^ u i) * c) := by
      have hX : ∀ j, subst (Matrix.diagonal d) (X j) = C (d j) * X j := fun j => by
        rw [subst_X, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Matrix.diagonal_apply_ne _ hij]
        · simp
      rw [monomial_eq, monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
      simp only [map_pow, hX, mul_pow, Finset.prod_mul_distrib, algHom_C, algebraMap_eq, map_mul,
        map_prod]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hu
    · rw [hu]
    · simp
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, mul_add]

lemma coeff_diagPS_smul (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0) (t : kˣ) (f : CubicForm k)
    (m : Mon3) : ((diagPS r hr).toHom t • f).1.coeff m.1 =
      ((t ^ weight r m : kˣ) : k) * f.1.coeff m.1 := by
  rw [smul_val, coe_diagPS, diagMat, coeff_subst_diagonal]
  congr 1
  simp only [weight, Fin.prod_univ_four, Fin.sum_univ_four, _root_.zpow_add, Units.val_mul]
  simp [mul_comm _ (r _), _root_.zpow_mul]

/-- Every family of 20 coefficients comes from a cubic form. -/
lemma exists_form (c : Mon3 → k) : ∃ h : CubicForm k, ∀ m : Mon3, h.1.coeff m.1 = c m := by
  classical
  refine ⟨∑ n : Mon3, c n • ⟨monomial n.1 1, isHomogeneous_monomial 1 n.2⟩, fun m => ?_⟩
  rw [Submodule.coe_sum, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    have : b.1 ≠ m.1 := fun e => hb (Subtype.ext e)
    simp [coeff_monomial, this.symm]
  · simp

lemma nonneg_of_hasLimit_diag [Infinite k] {r : Fin 4 → ℤ} {hr : ∑ i, r i = 0} {f h : CubicForm k}
    (H : HasLimit (diagPS r hr) f h) (m : Mon3) (hm : f.1.coeff m.1 ≠ 0) : 0 ≤ weight r m := by
  obtain ⟨F, hF, -⟩ := H
  by_contra hw
  push Not at hw
  have hp : Polynomial.X ^ (-weight r m).toNat * F m = Polynomial.C (f.1.coeff m.1) :=
    poly_eq_of_units fun t => by
      rw [Polynomial.eval_mul, ← hF t m, coeff_diagPS_smul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, ← mul_assoc]
      have : t ^ (-weight r m).toNat * t ^ weight r m = 1 := by
        rw [← zpow_natCast, ← _root_.zpow_add, Int.toNat_of_nonneg (by omega), neg_add_cancel,
          zpow_zero]
      have := congrArg Units.val this
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at this
      rw [this, one_mul]
  apply hm
  have := congrArg (Polynomial.eval 0) hp
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    zero_pow (by omega), zero_mul] at this
  exact this.symm

lemma pos_of_hasLimit_diag_zero [Infinite k] {r : Fin 4 → ℤ} {hr : ∑ i, r i = 0} {f : CubicForm k}
    (H : HasLimit (diagPS r hr) f 0) (m : Mon3) (hm : f.1.coeff m.1 ≠ 0) : 0 < weight r m := by
  refine lt_of_le_of_ne (nonneg_of_hasLimit_diag H m hm) fun h0 => hm ?_
  obtain ⟨F, hF, hz⟩ := H
  have hp : F m = Polynomial.C (f.1.coeff m.1) := poly_eq_of_units fun t => by
    rw [← hF t m, coeff_diagPS_smul, ← h0]; simp
  have := hz m
  rw [hp, Polynomial.eval_C] at this
  simpa using this.symm

lemma exists_hasLimit_diag (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0) (f : CubicForm k)
    (H : ∀ m : Mon3, f.1.coeff m.1 ≠ 0 → 0 ≤ weight r m) : ∃ h, HasLimit (diagPS r hr) f h := by
  let F : Mon3 → Polynomial k := fun m =>
    Polynomial.C (f.1.coeff m.1) * Polynomial.X ^ (weight r m).toNat
  obtain ⟨h, hh⟩ := exists_form fun m => (F m).eval 0
  refine ⟨h, F, fun t m => ?_, hh⟩
  rw [coeff_diagPS_smul]
  by_cases hm : f.1.coeff m.1 = 0
  · simp [F, hm]
  · have : t ^ weight r m = t ^ (weight r m).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (H m hm)]
    rw [this, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Units.val_pow_eq_pow_val, mul_comm]

lemma hasLimit_diag_zero (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0) (f : CubicForm k)
    (H : ∀ m : Mon3, f.1.coeff m.1 ≠ 0 → 0 < weight r m) : HasLimit (diagPS r hr) f 0 := by
  refine ⟨fun m => Polynomial.C (f.1.coeff m.1) * Polynomial.X ^ (weight r m).toNat,
    fun t m => ?_, fun m => ?_⟩
  · rw [coeff_diagPS_smul]
    by_cases hm : f.1.coeff m.1 = 0
    · simp [hm]
    · have : t ^ weight r m = t ^ (weight r m).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (H m hm).le]
      rw [this, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Units.val_pow_eq_pow_val, mul_comm]
  · by_cases hm : f.1.coeff m.1 = 0
    · simp [hm]
    · have := H m hm
      have : (weight r m).toNat ≠ 0 := by omega
      simp [this]

/-- Limits are transported by coordinate changes. -/
lemma HasLimit.conj {ρ σ : OnePS k} {f h : CubicForm k} (g : SL(4, k))
    (hσ : ∀ t, g * ρ.toHom t * g⁻¹ = σ.toHom t) (H : HasLimit ρ f h) :
    HasLimit σ (g • f) (g • h) := by
  obtain ⟨F, hF, h0⟩ := H
  obtain ⟨M, hM⟩ := exists_coeff_matrix g
  refine ⟨fun m => ∑ n, F n * Polynomial.C (M m n), fun t m => ?_, fun m => ?_⟩
  · rw [← hσ t, mul_smul, inv_smul_smul, mul_smul, hM]
    simp [Polynomial.eval_finsetSum, hF]
  · rw [hM]
    simp [Polynomial.eval_finsetSum, h0]

/-! ### From `GL₄` to `SL₄` -/

/-- The scalar matrix `a` multiplies a cubic form by `a³`. -/
lemma subst_scalar (a : k) (f : CubicForm k) :
    subst (Matrix.diagonal fun _ => a) f.1 = C (a ^ 3) * f.1 := by
  ext m
  rw [coeff_subst_diagonal, coeff_C_mul]
  by_cases hm : m.degree = 3
  · rw [Finset.prod_pow_eq_pow_sum, ← hm, Finsupp.degree_eq_sum]
  · rw [f.2.coeff_eq_zero hm, mul_zero, mul_zero]

/-- An invertible coordinate change agrees with one in `SL₄` up to a nonzero scalar. -/
lemma exists_sl_of_isUnit [IsAlgClosed k] (g : Matrix (Fin 4) (Fin 4) k) (hg : g.det ≠ 0) :
    ∃ (g' : SL(4, k)) (a : kˣ), ∀ f : CubicForm k, (g' • f).1 = C (a : k) * subst g f.1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (g.det⁻¹) (n := 4) (by norm_num)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at ha
    exact inv_ne_zero hg ha.symm
  refine ⟨⟨g * Matrix.diagonal fun _ => a, ?_⟩, Units.mk0 (a ^ 3) (pow_ne_zero 3 ha0), fun f => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ha, mul_inv_cancel₀ hg]
  · change subst (g * Matrix.diagonal fun _ => a) f.1 = _
    rw [subst_mul, AlgHom.comp_apply, subst_scalar, map_mul, algHom_C, algebraMap_eq, Units.val_mk0]

/-- Forms that differ by an invertible coordinate change and a nonzero scalar are in one orbit. -/
lemma sameOrbit_of_subst [IsAlgClosed k] {f h : CubicForm k} (g : Matrix (Fin 4) (Fin 4) k)
    (hg : g.det ≠ 0) (c : k) (hc : c ≠ 0) (H : h.1 = C c * subst g f.1) : SameOrbit f h := by
  obtain ⟨g', a, hg'⟩ := exists_sl_of_isUnit g hg
  refine ⟨g', Units.mk0 c hc * a⁻¹, Subtype.ext ?_⟩
  change h.1 = ((Units.mk0 c hc * a⁻¹ : kˣ) : k) • (g' • f).1
  rw [hg' f, H, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  simp

end CubicGIT
