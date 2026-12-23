import GITCubicSurfaces.Luna.Tangent
import GITCubicSurfaces.Luna.EtaleAt

/-!
# The tangent map at `(1, 0)` is injective, and `phi` is étale there

Blueprint M8.4, first part, end.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix Algebra
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-! ### Coefficients of `M · f₀ + h(s)` -/

/-- Exponents of `X a * X b * X c`. -/
def cnt (a b c t : Fin 4) : ℕ := (if a = t then 1 else 0) + (if b = t then 1 else 0) + (if c = t then 1 else 0)

/-- The monomial `X a * X b * X c`. -/
noncomputable def mabc (a b c : Fin 4) : Mon3 :=
  ⟨Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1, by
    simp only [map_add, Finsupp.degree_single]⟩

lemma mabc_apply (a b c t : Fin 4) : (mabc a b c).1 t = cnt a b c t := by
  simp only [mabc, Finsupp.add_apply, Finsupp.single_apply, cnt, eq_comm]

lemma coeff_mabc (a b c a' b' c' : Fin 4) : (X a * X b * X c : MvPolynomial (Fin 4) k).coeff (mabc a' b' c').1 =
    if (∀ t, cnt a b c t = cnt a' b' c' t) then 1 else 0 := by
  classical
  have h1 : (X a * X b * X c : MvPolynomial (Fin 4) k) = monomial (mabc a b c).1 1 := by
    simp only [X, monomial_mul_monomial, one_mul, mabc]
  rw [h1, coeff_monomial]
  have : (mabc a b c).1 = (mabc a' b' c').1 ↔ ∀ t, cnt a b c t = cnt a' b' c' t := by
    rw [Finsupp.ext_iff]; simp only [mabc_apply]
  simp only [← this, eq_comm]

lemma wF_eq (M : Fin 4 → Fin 4 → k) (s : Fin 3 ⊕ Fin 3 → k) : wF M s =
    ∑ i, (C (M i 0) * (X i * X 1 * X 2) + C (M i 1) * (X i * X 0 * X 2) + C (M i 2) * (X i * X 0 * X 1) +
      C (3 * M i 3) * (X i * X 3 * X 3)) +
    ∑ i : Fin 3, (C (s (.inl i)) * (X i.castSucc * X i.castSucc * X i.castSucc) +
      C (s (.inr i)) * (X i.castSucc * X i.castSucc * X 3)) := by
  have h3 : C (3 : k) = (3 : MvPolynomial (Fin 4) k) := map_ofNat C 3
  simp only [wF, Finset.sum_add_distrib, Finset.sum_mul, map_mul, h3]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      exact Finset.sum_congr rfl fun i _ => by ring
  · refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun i _ => by ring

lemma wF_eq' (M : Fin 4 → Fin 4 → k) (s : Fin 3 ⊕ Fin 3 → k) : wF M s =
    ∑ i, (C (M i 0) * (X i * X 1 * X 2) + C (M i 1) * (X i * X 0 * X 2) + C (M i 2) * (X i * X 0 * X 1) +
      C (3 * M i 3) * (X i * X 3 * X 3)) +
    ((C (s (.inl 0)) * (X 0 * X 0 * X 0) + C (s (.inr 0)) * (X 0 * X 0 * X 3)) +
     (C (s (.inl 1)) * (X 1 * X 1 * X 1) + C (s (.inr 1)) * (X 1 * X 1 * X 3)) +
     (C (s (.inl 2)) * (X 2 * X 2 * X 2) + C (s (.inr 2)) * (X 2 * X 2 * X 3))) := by
  rw [wF_eq, Fin.sum_univ_three]; rfl

lemma f₀_eq3 : (f₀ : CubicForm k).1 = X 0 * X 1 * X 2 + X 3 * X 3 * X 3 := by
  simp only [f₀]; ring

/-- The Lie algebra of the stabilizer of `[f₀]`. -/
lemma lie_stab [CharZero k] (M : Fin 4 → Fin 4 → k) (s : Fin 3 ⊕ Fin 3 → k) (l : k)
    (h : ∀ m : Mon3, (wF M s).coeff m.1 = l * coeffs (f₀ : CubicForm k) m) :
    (∀ x, s x = 0) ∧ (∀ i j, i ≠ j → M i j = 0) ∧ M 0 0 + M 1 1 + M 2 2 = 3 * M 3 3 := by
  have H : ∀ a b c, _ := fun a b c => h (mabc a b c)
  simp only [wF_eq', coeffs, f₀_eq3, Fin.sum_univ_four, MvPolynomial.coeff_add,
    MvPolynomial.coeff_C_mul, coeff_mabc] at H
  have three : (3 : k) ≠ 0 := three_ne_zero
  have a1 := H 0 0 0; have a2 := H 1 1 1; have a3 := H 2 2 2
  have b1 := H 0 0 3; have b2 := H 1 1 3; have b3 := H 2 2 3
  have c1 := H 1 1 2; have c2 := H 1 2 2; have c3 := H 1 2 3
  have d1 := H 0 0 2; have d2 := H 0 2 2; have d3 := H 0 2 3
  have e1 := H 0 0 1; have e2 := H 0 1 1; have e9 := H 0 1 3
  have g1 := H 0 3 3; have g2 := H 1 3 3; have g3 := H 2 3 3
  have t1 := H 0 1 2; have t2 := H 3 3 3
  clear H h
  simp +decide [three] at a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 e9 g1 g2 g3 t1 t2
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) <;> fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  · rw [t1, t2]

/-! ### The kernel -/

variable [CharZero k] [IsAlgClosed k] {D : ChartData k} (S : SliceData D)

/-- A linear function on weights, given by a diagonal matrix. -/
def lw (M : Fin 4 → Fin 4 → k) (χ : Wt) : k :=
  χ.1 * M 3 3 + ∑ i : Fin 3, χ.2 i * (M i.castSucc i.castSucc - M 3 3)

omit [CharZero k] [IsAlgClosed k] in
lemma lw_add (M : Fin 4 → Fin 4 → k) (χ ψ : Wt) : lw M (χ + ψ) = lw M χ + lw M ψ := by
  simp only [lw, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

omit [CharZero k] [IsAlgClosed k] in
lemma lw_zero (M : Fin 4 → Fin 4 → k) : lw M 0 = 0 := by simp [lw]

omit [CharZero k] [IsAlgClosed k] in
lemma lw_single (M : Fin 4 → Fin 4 → k) (e n : ℤ) (i : Fin 3) :
    lw M (e, Pi.single i n) = e * M 3 3 + n * (M i.castSucc i.castSucc - M 3 3) := by
  unfold lw
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [CharZero k] [IsAlgClosed k] in
lemma lw_triv (M : Fin 4 → Fin 4 → k) (hM : M 0 0 + M 1 1 + M 2 2 = 3 * M 3 3) {χ : Wt}
    (h : trivWt χ = 0) : lw M χ = 0 := by
  simp only [trivWt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero] at h
  obtain ⟨h0, h1, h2⟩ := h
  have h1' : χ.2 0 = χ.2 2 := sub_eq_zero.mp h1
  have h2' : χ.2 1 = χ.2 2 := sub_eq_zero.mp h2
  rw [lw, h0, Fin.sum_univ_three, h1', h2']
  change (((0 : ℤ) : k)) * M 3 3 + ((χ.2 2 : k) * (M 0 0 - M 3 3) + (χ.2 2 : k) * (M 1 1 - M 3 3) +
    (χ.2 2 : k) * (M 2 2 - M 3 3)) = 0
  rw [Int.cast_zero]
  linear_combination (χ.2 2 : k) * hM

/-- The coordinates as elements of `C1`. -/
noncomputable def zE (i : Option Idx) : C1 k := ⟨zc i, zc_mem i⟩

omit [IsAlgClosed k] in
/-- The derivation multiplies each coordinate by a linear function of its weight. -/
lemma der_zE {δ : C1 k →ₗ[k] k} (hδ : IsPtDer (evPt (C1 k) (pt₁ k)) δ)
    (hs : ∀ x, δ (sE x) = 0) (hM : ∀ i j, i ≠ j → δ (gE i j) = 0)
    (htr : δ (gE 0 0) + δ (gE 1 1) + δ (gE 2 2) = 3 * δ (gE 3 3)) (i : Option Idx) :
    δ (zE i) = lw (fun i j => δ (gE i j)) (wtc i) * (zE i).1 (pt₁ k) := by
  rcases i with _ | ⟨i, j⟩ | i
  · -- the inverse determinant
    let dE : C1 k := ⟨fun p => p.1.1.det, det_mem⟩
    have h1 : zE none * dE = (1 : C1 k) := Subtype.ext (funext fun p => inv_mul_cancel₀ p.2.1)
    have h2 := hδ (zE none) dE
    rw [h1, hδ.one] at h2
    have h3 : evPt (C1 k) (pt₁ k) dE = 1 := by
      change (1 : Matrix (Fin 4) (Fin 4) k).det = 1; simp
    have h4 : evPt (C1 k) (pt₁ k) (zE none) = 1 := by
      change ((1 : Matrix (Fin 4) (Fin 4) k).det)⁻¹ = 1; simp
    have h5 : δ dE = ∑ i, δ (gE i i) := by
      have e1 : dE = (Matrix.of fun i j => (gE i j : C1 k)).det := by
        apply Subtype.ext; funext p
        change _ = evPt (C1 k) p (Matrix.of fun i j => (gE i j : C1 k)).det
        rw [AlgHom.map_det]; rfl
      have e2 : hδ.toDual dE = ∏ i, (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (δ (gE i i)) : DualNumber k) := by
        rw [e1, AlgHom.map_det, ← Matrix.det_diagonal]
        congr 1
        refine Matrix.ext fun i j => ?_
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          refine eq_of_fst_snd ?_ ?_
          · change (hδ.toDual (gE i i)).fst = _
            rw [hδ.toDual_fst]
            change (1 : Matrix (Fin 4) (Fin 4) k) i i = _; simp
          · change (hδ.toDual (gE i i)).snd = _
            rw [hδ.toDual_snd]; simp
        · rw [Matrix.diagonal_apply_ne _ hij]
          refine eq_of_fst_snd ?_ ?_
          · change (hδ.toDual (gE i j)).fst = _
            rw [hδ.toDual_fst]
            change (1 : Matrix (Fin 4) (Fin 4) k) i j = _; simp [hij]
          · change (hδ.toDual (gE i j)).snd = _
            rw [hδ.toDual_snd, hM i j hij]; simp
      have e3 := congrArg TrivSqZeroExt.snd e2
      rw [hδ.toDual_snd] at e3
      rw [e3, Fin.prod_univ_four, Fin.sum_univ_four]
      simp [TrivSqZeroExt.snd_mul]
      ring
    rw [h3, h4, h5, Fin.sum_univ_four] at h2
    change δ (zE none) = _ * evPt (C1 k) (pt₁ k) (zE none)
    rw [h4]
    have h6 : lw (fun i j => δ (gE i j)) (wtc none) = -4 * δ (gE 3 3) := by simp [lw, wtc]
    rw [h6]
    linear_combination -h2 - htr
  · change δ (gE i j) = _ * (1 : Matrix (Fin 4) (Fin 4) k) i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, mul_one]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · have : wtc (some (.inl (Fin.last 3, Fin.last 3))) = (1, 0) := by simp only [wtc, Fin.lastCases_last]
        rw [this]; simp [lw]
      · have : wtc (some (.inl (i.castSucc, i.castSucc))) = (1, Pi.single i 1) := by
          simp only [wtc, Fin.lastCases_castSucc]
        rw [this, lw_single]; simp
    · rw [hM i j hij, Matrix.one_apply_ne hij, mul_zero]
  · change δ (sE i) = _ * (0 : k)
    rw [hs, mul_zero]

omit [IsAlgClosed k] in
lemma der_mon {δ : C1 k →ₗ[k] k} (hδ : IsPtDer (evPt (C1 k) (pt₁ k)) δ) (M : Fin 4 → Fin 4 → k)
    (h : ∀ i, δ (zE i) = lw M (wtc i) * (zE i).1 (pt₁ k)) (m : Option Idx → ℕ) :
    δ ⟨mon m, mon_mem m⟩ = lw M (wtm m) * mon m (pt₁ k) := by
  classical
  let G : Wt → C1 k → Prop := fun χ F => δ F = lw M χ * evPt (C1 k) (pt₁ k) F
  have hone : G 0 1 := by change δ 1 = _; rw [hδ.one, lw_zero, zero_mul]
  have hmul : ∀ χ ψ F F', G χ F → G ψ F' → G (χ + ψ) (F * F') := by
    intro χ ψ F F' h1 h2
    change δ _ = _
    rw [hδ, h1, h2, lw_add, map_mul]; ring
  have hpow : ∀ χ F (n : ℕ), G χ F → G (n • χ) (F ^ n) := by
    intro χ F n h1
    induction n with
    | zero => rw [zero_smul, pow_zero]; exact hone
    | succ n ih => rw [succ_nsmul, pow_succ]; exact hmul _ _ _ _ ih h1
  have hprod : ∀ s : Finset (Option Idx), G (∑ i ∈ s, m i • wtc i) (∏ i ∈ s, zE i ^ m i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hone
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact hmul _ _ _ _ (hpow _ _ _ (h a)) ih
  have e : (⟨mon m, mon_mem m⟩ : C1 k) = ∏ i, zE i ^ m i := by
    apply Subtype.ext
    exact (map_prod (C1 k).val (fun i => zE i ^ m i) Finset.univ).symm
  have := hprod Finset.univ
  rw [← e] at this
  exact this

/-- The tangent map is injective. -/
lemma tangent_inj (δ : ringB S.θ →ₗ[k] k) (hδ : IsPtDer (evPt (ringB S.θ) (p₀ S)) δ)
    (h0 : ∀ a, δ (phi S a) = 0) : δ = 0 := by
  obtain ⟨E, hE, hEδ⟩ := exists_lift (pt₁ k) (δ ∘ₗ (ρB S.θ).toLinearMap) (fun a b => by
    change δ (ρB S.θ (a * b)) = _
    rw [map_mul, hδ]; rfl)
  set M : Fin 4 → Fin 4 → k := fun i j => E (gE i j) with hMdef
  set s : Fin 3 ⊕ Fin 3 → k := fun x => E (sE x) with hsdef
  obtain ⟨Φ, hf, h1, h2⟩ := exists_Phi S M s
  have k1 : Φ.comp (ρC S.θ) = hE.toDual := by
    apply fnAway_ext qY_ne qY_surj
    rintro (⟨i, j⟩ | x)
    · rw [← gE_eq]; exact h1 i j
    · rw [← sE_eq]; exact h2 x
  have k2 : Φ.comp (iθ S) = hδ.toDual := by
    apply ringB_ext S.hinv
    ext b : 1
    refine (DFunLike.congr_fun k1 (iBC b)).trans ?_
    refine eq_of_fst_snd ?_ ?_
    · rw [hE.toDual_fst, AlgHom.comp_apply, hδ.toDual_fst]; rfl
    · rw [hE.toDual_snd, AlgHom.comp_apply, hδ.toDual_snd]; exact hEδ b
  have hw : ∀ j : Mon3, (wF M s).coeff j.1 = (wF M s).coeff mxyz.1 * coeffs (f₀ : CubicForm k) j := by
    have hI0 : evalAt D.I (f₀ : CubicForm k) ≠ 0 := D.h₀
    intro j
    set t : Mon3 → DualNumber k := fun j => hδ.toDual (phi S (D.T mxyz j)) with ht
    have ht1 : ∀ j, (t j).fst = coeffs (f₀ : CubicForm k) j / evalAt D.I (f₀ : CubicForm k) := fun j => by
      rw [hδ.toDual_fst]
      change (D.T mxyz j).1 (S.xp (p₀ S)) = _
      rw [xp_p₀, T_x₀]
    have ht2 : ∀ j, (t j).snd = 0 := fun j => by rw [hδ.toDual_snd, h0]
    have e : ∀ j, t j * Φ (aeval Kf D.I) = Φ (Kf j) * Φ (Kf mxyz) ^ (D.d - 1) := fun j => by
      rw [← map_pow, ← map_mul, ← phi_T, map_mul]
      congr 1
      exact (DFunLike.congr_fun k2 (phi S (D.T mxyz j))).symm
    have hu : IsUnit (Φ (aeval Kf D.I)) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hf, aeval_Kf, xp_p₀]
      exact isUnit_iff_ne_zero.mpr hI0
    have e2 : Φ (Kf j) * t mxyz = Φ (Kf mxyz) * t j := by
      apply hu.mul_right_cancel
      rw [mul_assoc, mul_assoc, e, e]; ring
    have e3 := congrArg TrivSqZeroExt.snd e2
    rw [dual_Kf Φ M s h1 h2, dual_Kf Φ M s h1 h2] at e3
    simp only [TrivSqZeroExt.snd_mul, ht1, ht2, coeffs_f₀_mxyz, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, smul_zero, zero_add, op_smul_eq_smul, smul_eq_mul] at e3
    field_simp at e3
    linear_combination e3
  obtain ⟨hs, hM, htr⟩ := lie_stab M s _ hw
  have hz := der_zE hE hs hM htr
  -- `E` kills the torus invariants
  have hk : ∀ b : B1 k, δ (ρB S.θ b) = 0 := by
    intro b
    have h3 : b.1 ∈ (LinearMap.ker E).map (C1 k).val.toLinearMap := by
      refine CT_induction ((mem_B1_iff b.1).mp b.2).1 _ fun m hm => ?_
      refine ⟨⟨mon m, mon_mem m⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, der_mon hE _ hz, lw_triv _ htr hm, zero_mul]
    obtain ⟨c, hc, hcb⟩ := h3
    have : c = iBC b := Subtype.ext hcb
    rw [this] at hc
    exact (hEδ b).symm.trans hc
  have k3 : hδ.toDual = (Algebra.ofId k (DualNumber k)).comp (evPt (ringB S.θ) (p₀ S)) := by
    apply ringB_ext S.hinv
    ext b : 1
    refine eq_of_fst_snd ?_ ?_
    · rw [AlgHom.comp_apply, hδ.toDual_fst]; rfl
    · rw [AlgHom.comp_apply, hδ.toDual_snd, hk]; rfl
  ext F
  have := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun k3 F)
  rw [hδ.toDual_snd] at this
  exact this

/-- `phi` is étale at the base point. -/
theorem phi_etaleAt :
    haveI := ringB_smooth S.hinv
    letI := (phi S).toRingHom.toAlgebra
    haveI := RingHom.ker_isPrime (evPt (ringB S.θ) (p₀ S)).toRingHom
    Algebra.IsEtaleAt D.ringA (RingHom.ker (evPt (ringB S.θ) (p₀ S)).toRingHom) := by
  haveI := ringB_smooth S.hinv
  exact isEtaleAt_of_tangent (phi S) (evPt _ (p₀ S)) (tangent_inj S) (tangent_surj S)

end CubicGIT
