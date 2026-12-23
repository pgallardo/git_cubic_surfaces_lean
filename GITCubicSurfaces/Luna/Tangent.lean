import GITCubicSurfaces.Luna.Theta
import GITCubicSurfaces.Slice.Normal

/-!
# `phi` is étale at `(1, 0)`

Blueprint M8.4, first part. The tangent map at the base point is `(M, s) ↦ M · f₀ + h(s)`, which is onto
by Lemma `normal`; its kernel is the Lie algebra of `𝐇`, which kills the functions on `Y`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix Algebra
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- `M · f₀ + h(s)`, the tangent map. -/
noncomputable def wF (M : Fin 4 → Fin 4 → k) (s : Fin 3 ⊕ Fin 3 → k) : MvPolynomial (Fin 4) k :=
  let l : Fin 4 → MvPolynomial (Fin 4) k := fun j => ∑ i, C (M i j) * X i
  l 0 * (X 1 * X 2) + l 1 * (X 0 * X 2) + l 2 * (X 0 * X 1) + l 3 * (3 * X 3 ^ 2) +
    ∑ i : Fin 3, (C (s (.inl i)) * X i.castSucc ^ 3 + C (s (.inr i)) * (X i.castSucc ^ 2 * X 3))

lemma dual_alg {P : Type*} [CommRing P] (e : P) (he : e * e = 0) (x l : Fin 4 → P) (u v : Fin 3 → P) :
    (x 0 + e * l 0) * (x 1 + e * l 1) * (x 2 + e * l 2) + (x 3 + e * l 3) ^ 3 +
      ∑ i : Fin 3, (e * u i * (x i.castSucc + e * l i.castSucc) ^ 3 +
        e * v i * ((x i.castSucc + e * l i.castSucc) ^ 2 * (x 3 + e * l 3))) =
    x 0 * x 1 * x 2 + x 3 ^ 3 + e * (l 0 * (x 1 * x 2) + l 1 * (x 0 * x 2) + l 2 * (x 0 * x 1) +
      l 3 * (3 * x 3 ^ 2) + ∑ i : Fin 3, (u i * x i.castSucc ^ 3 + v i * (x i.castSucc ^ 2 * x 3))) := by
  have h1 : ∀ a b : P, (a + e * b) ^ 2 = a ^ 2 + e * (2 * a * b) := fun a b => by
    linear_combination b ^ 2 * he
  have h2 : ∀ a b : P, (a + e * b) ^ 3 = a ^ 3 + e * (3 * a ^ 2 * b) := fun a b => by
    linear_combination (3 * a * b ^ 2 + e * b ^ 3) * he
  have h3 : ∀ a b : P, e * a * (a + e * b) = e * a * a := fun a b => by
    linear_combination a * b * he
  have h4 : ∀ i : Fin 3, e * u i * (x i.castSucc + e * l i.castSucc) ^ 3 +
      e * v i * ((x i.castSucc + e * l i.castSucc) ^ 2 * (x 3 + e * l 3)) =
      e * (u i * x i.castSucc ^ 3 + v i * (x i.castSucc ^ 2 * x 3)) := fun i => by
    rw [h1, h2]
    linear_combination (u i * (3 * x i.castSucc ^ 2 * l i.castSucc) + v i * (x i.castSucc ^ 2 * l 3 +
      2 * x i.castSucc * l i.castSucc * x 3 + e * (2 * x i.castSucc * l i.castSucc * l 3))) * he
  rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.mul_sum, h2]
  linear_combination (l 0 * l 1 * x 2 + l 0 * x 1 * l 2 + x 0 * l 1 * l 2 + e * l 0 * l 1 * l 2) * he

/-- The form `g · F_s` at first order. -/
lemma uForm_dual (M : Fin 4 → Fin 4 → k) (s : Fin 3 ⊕ Fin 3 → k) :
    uForm (R := DualNumber k) (fun i j => TrivSqZeroExt.inl ((1 : Matrix (Fin 4) (Fin 4) k) i j) + TrivSqZeroExt.inr (M i j))
      (fun x => TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr (s x)) =
    MvPolynomial.map (TrivSqZeroExt.inlHom k k) (f₀ : CubicForm k).1 +
      C (DualNumber.eps : DualNumber k) * MvPolynomial.map (TrivSqZeroExt.inlHom k k) (wF M s) := by
  have hr : ∀ r : k, (TrivSqZeroExt.inr r : DualNumber k) = DualNumber.eps * TrivSqZeroExt.inlHom k k r := by
    intro r; ext <;> simp
  have hl : ∀ j : Fin 4, ∑ i, C (TrivSqZeroExt.inl ((1 : Matrix (Fin 4) (Fin 4) k) i j) +
      TrivSqZeroExt.inr (M i j) : DualNumber k) * X i =
      X j + C (DualNumber.eps : DualNumber k) * ∑ i, C (TrivSqZeroExt.inlHom k k (M i j)) * X i := by
    intro j
    simp only [hr, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Matrix.one_apply_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    · exact Finset.sum_congr rfl fun i _ => by ring
  have he : (C (DualNumber.eps : DualNumber k) : MvPolynomial (Fin 4) (DualNumber k)) * C DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have key := dual_alg _ he (X : Fin 4 → MvPolynomial (Fin 4) (DualNumber k))
    (fun j => ∑ i, C (TrivSqZeroExt.inlHom k k (M i j)) * X i)
    (fun i => C (TrivSqZeroExt.inlHom k k (s (.inl i)))) (fun i => C (TrivSqZeroExt.inlHom k k (s (.inr i))))
  have h3 : (3 : MvPolynomial (Fin 4) k) = C 3 := (map_ofNat C 3).symm
  simp only [uForm, hl]
  simp only [wF, f₀, map_add, map_mul, map_pow, map_sum, MvPolynomial.map_C,
    MvPolynomial.map_X, map_ofNat, TrivSqZeroExt.inl_zero, zero_add, hr]
  exact key

section
variable {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k}

lemma gE_eq (i j : Fin 4) : (gE i j : ringC θ) = fnPoly _ _ (X (.inl (i, j))) :=
  Subtype.ext (funext fun p => by rw [fnPoly_apply, eval_X]; rfl)

lemma sE_eq (x : Fin 3 ⊕ Fin 3) : (sE x : ringC θ) = fnPoly _ _ (X (.inr x)) :=
  Subtype.ext (funext fun p => by rw [fnPoly_apply, eval_X]; rfl)

/-- The coefficients of `g · F_s` along a tangent vector. -/
lemma dual_Kf (Φ : ringC θ →ₐ[k] DualNumber k) (M : Fin 4 → Fin 4 → k) (s : Fin 3 ⊕ Fin 3 → k)
    (h1 : ∀ i j, Φ (gE i j) = TrivSqZeroExt.inl ((1 : Matrix (Fin 4) (Fin 4) k) i j) + TrivSqZeroExt.inr (M i j))
    (h2 : ∀ x, Φ (sE x) = TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr (s x)) (m : Mon3) :
    Φ (Kf m) = TrivSqZeroExt.inl (coeffs (f₀ : CubicForm k) m) + TrivSqZeroExt.inr ((wF M s).coeff m.1) := by
  rw [Kf, ← AlgHom.coe_toRingHom, ← MvPolynomial.coeff_map, map_uForm]
  simp only [AlgHom.coe_toRingHom, h1, h2]
  rw [uForm_dual, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  ext <;> simp [coeffs]
end

/-- The monomial `xyz`. -/
noncomputable def mxyz : Mon3 := ⟨Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1, by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_four]⟩

lemma f₀_eq_monomial : (f₀ : CubicForm k).1 = monomial mxyz.1 1 + monomial (Finsupp.single 3 3) 1 := by
  simp only [f₀, mxyz, X_pow_eq_monomial]
  congr 1
  simp only [X, monomial_mul_monomial, one_mul]

lemma coeffs_f₀_mxyz : coeffs (f₀ : CubicForm k) mxyz = 1 := by
  classical
  have h : Finsupp.single 3 3 ≠ (mxyz.1 : Fin 4 →₀ ℕ) := fun h => by
    have := DFunLike.congr_fun h 3
    simp [mxyz] at this
  rw [coeffs, f₀_eq_monomial, MvPolynomial.coeff_add, coeff_monomial, coeff_monomial, ite_eq_left rfl,
    ite_eq_right h.symm, add_zero]

variable [CharZero k] [IsAlgClosed k] {D : ChartData k} (S : SliceData D)

lemma aeval_Kf (P : MvPolynomial Mon3 k) (p : Yp S.θ) :
    (aeval (Kf : Mon3 → ringC S.θ) P).1 p = evalAt P (S.xp p).1 := by
  have : (evPt (ringC S.θ) p).comp (aeval Kf) = aeval (coeffs (S.xp p).1) := by
    apply MvPolynomial.algHom_ext
    intro m
    rw [AlgHom.comp_apply, aeval_X, aeval_X]; exact Kf_apply m p
  have h := DFunLike.congr_fun this P
  rw [MvPolynomial.aeval_eq_eval] at h; exact h

/-- `φ(T_mj) · I = K_j · K_m^(d-1)`. -/
lemma phi_T (m j : Mon3) : (⟨_, ringB_le (phi S (D.T m j)).2⟩ : ringC S.θ) * aeval Kf D.I =
    Kf j * Kf m ^ (D.d - 1) := by
  apply Subtype.ext; funext p
  change (D.T m j).1 (S.xp p) * (aeval (Kf : Mon3 → ringC S.θ) D.I).1 p =
    (Kf j : ringC S.θ).1 p * (Kf m : ringC S.θ).1 p ^ (D.d - 1)
  rw [aeval_Kf, Kf_apply, Kf_apply, ChartData.T_apply, div_mul_cancel₀ _ (S.xp p).2]; rfl

/-- Maps from the chart ring are determined by the values of `T_mj`. -/
lemma ringA_ext {R : Type u} [CommRing R] [Algebra k R] {Φ Ψ : D.ringA →ₐ[k] R} (m : Mon3)
    (hu : IsUnit (Φ (D.T m m))) (h : ∀ j, Φ (D.T m j) = Ψ (D.T m j)) : Φ = Ψ := by
  ext F
  obtain ⟨n, P, hPh, hP⟩ := F.2
  have h1 := D.point_formula Φ m F n P hPh hP
  have h2 := D.point_formula Ψ m F n P hPh hP
  simp only [← h] at h2
  exact (hu.pow _).mul_right_cancel (h1.symm.trans h2)

lemma exists_Phi (M : Fin 4 → Fin 4 → k) (s : Fin 3 ⊕ Fin 3 → k) :
    ∃ Φ : ringC S.θ →ₐ[k] DualNumber k, (∀ F, (Φ F).fst = F.1 (p₀ S)) ∧
      (∀ i j, Φ (gE i j) = TrivSqZeroExt.inl ((1 : Matrix (Fin 4) (Fin 4) k) i j) + TrivSqZeroExt.inr (M i j)) ∧
      ∀ x, Φ (sE x) = TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr (s x) := by
  obtain ⟨Φ, h1, h2⟩ := fnAway_exists_dual (c := cY S.θ) (q := qY S.θ) qY_ne qY_surj (p₀ S)
    (Sum.elim (fun ij => M ij.1 ij.2) s)
  exact ⟨Φ, h1, fun i j => by rw [gE_eq, h2]; rfl, fun x => by rw [sE_eq, h2]; rfl⟩

/-- The inclusion. -/
noncomputable def iθ : ringB S.θ →ₐ[k] ringC S.θ := Subalgebra.inclusion ringB_le

lemma T_x₀ (j : Mon3) : (D.T mxyz j).1 D.x₀ = coeffs (f₀ : CubicForm k) j / evalAt D.I (f₀ : CubicForm k) := by
  rw [ChartData.T_apply]
  change coeffs (f₀ : CubicForm k) j * coeffs (f₀ : CubicForm k) mxyz ^ _ / _ = _
  rw [coeffs_f₀_mxyz, one_pow, mul_one]; rfl

omit [CharZero k] [IsAlgClosed k] in
lemma eq_of_fst_snd {a b : DualNumber k} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  TrivSqZeroExt.ext h1 h2

lemma aeval_smul_homog {R : Type u} [CommRing R] [Algebra k R] {P : MvPolynomial Mon3 k} {d : ℕ}
    (hP : P.IsHomogeneous d) (c : k) (t : Mon3 → R) : aeval (fun j => c • t j) P = c ^ d • aeval t P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : m.degree = d := by
    have := hP (mem_support_iff.mp hm)
    rwa [weight_one_apply] at this
  rw [← mul_smul_comm]
  congr 1
  rw [← h1]
  simp only [Finsupp.prod, smul_pow, Finset.prod_smul]
  rw [Finset.prod_pow_eq_pow_sum]; rfl

lemma cancel_step {R : Type u} [CommRing R] [Algebra k R] {c : k} (hc : c ≠ 0) {x a b : R} {d : ℕ}
    (hd : 0 < d) (hb : IsUnit b) (h : x * (c ^ d • b ^ (d - 1)) = (c • a) * (c • b) ^ (d - 1)) : x = a := by
  rw [smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hd, mul_smul_comm] at h
  exact (hb.pow _).mul_right_cancel (smul_right_injective _ (pow_ne_zero d hc) h)

/-- The tangent map is onto. -/
lemma tangent_surj (ε : D.ringA →ₗ[k] k) (hε : IsPtDer ((evPt (ringB S.θ) (p₀ S)).comp (phi S)) ε) :
    ∃ δ : ringB S.θ →ₗ[k] k, IsPtDer (evPt (ringB S.θ) (p₀ S)) δ ∧ ∀ a, δ (phi S a) = ε a := by
  set I₀ := evalAt D.I (f₀ : CubicForm k) with hI₀
  have hI0 : I₀ ≠ 0 := D.h₀
  let t : Mon3 → DualNumber k := fun j => hε.toDual (D.T mxyz j)
  have ht1 : ∀ j, (t j).fst = coeffs (f₀ : CubicForm k) j / I₀ := fun j => by
    rw [IsPtDer.toDual_fst]
    change (D.T mxyz j).1 (S.xp (p₀ S)) = _
    rw [xp_p₀, T_x₀]
  -- solve `M f₀ + h(s) = w`
  obtain ⟨M, s, hMs⟩ : ∃ M s, ∀ j : Mon3, (wF M s).coeff j.1 = I₀ * (t j).snd := by
    have h := (thmC_normal (k := k)).2
    have hw : (formOf fun j => I₀ * (t j).snd).1 ∈ homogeneousSubmodule (Fin 4) k 3 := Subtype.property _
    rw [← h, Submodule.mem_sup] at hw
    obtain ⟨a, ha, b, hb, hab⟩ := hw
    obtain ⟨M, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ha
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hb
    refine ⟨fun i j => M (i, j), s, fun j => ?_⟩
    have e1 : wF (fun i j => M (i, j)) s = (formOf fun j => I₀ * (t j).snd).1 := by
      rw [← hab]
      obtain ⟨d0, d1, d2, d3⟩ := pderiv_f₀ (k := k)
      simp only [wF, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_four, d0, d1, d2, d3,
        Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, smul_eq_C_mul]
      ring
    rw [e1]
    exact congrFun (coeffs_formOf fun j => I₀ * (t j).snd) j
  obtain ⟨Φ, hf, h1, h2⟩ := exists_Phi S M s
  have hc : ∀ j, Φ (Kf j) = I₀ • t j := fun j => by
    rw [dual_Kf Φ M s h1 h2, hMs]
    refine eq_of_fst_snd ?_ ?_
    · rw [TrivSqZeroExt.fst_smul, ht1, smul_eq_mul, mul_div_cancel₀ _ hI0]; simp
    · simp
  have hum : IsUnit (t mxyz) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ht1, coeffs_f₀_mxyz, one_div]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hI0)
  have hIt : aeval t D.I = t mxyz ^ (D.d - 1) := by
    have := D.point_formula hε.toDual mxyz 1 1 D.I (by simpa using D.hI) (fun f => by
      change 1 * _ = _; rw [one_mul, pow_one])
    rw [map_one, one_mul, mul_one] at this; exact this
  have key : (Φ.comp (iθ S)).comp (phi S) = hε.toDual := by
    symm
    refine ringA_ext mxyz hum fun j => ?_
    have h3 := congrArg Φ (phi_T S mxyz j)
    rw [map_mul, map_mul, map_pow, hc, hc, comp_aeval_apply] at h3
    simp only [hc] at h3
    rw [aeval_smul_homog D.hI, hIt] at h3
    exact (cancel_step hI0 D.hd hum h3).symm
  refine ⟨(TrivSqZeroExt.sndHom k k).restrictScalars k ∘ₗ (Φ.comp (iθ S)).toLinearMap, ?_, fun a => ?_⟩
  · have h3 := isPtDer_of_dual (Φ.comp (iθ S))
    have h4 : (TrivSqZeroExt.fstHom k k k).comp (Φ.comp (iθ S)) = evPt (ringB S.θ) (p₀ S) :=
      AlgHom.ext fun F => hf _
    rwa [h4] at h3
  · have := DFunLike.congr_fun key a
    change ((Φ.comp (iθ S)).comp (phi S) a).snd = _
    rw [this, IsPtDer.toDual_snd]

end CubicGIT
