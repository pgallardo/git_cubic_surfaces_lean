import GITCubicSurfaces.Luna.Kernel
import GITCubicSurfaces.Axioms.Luna
import GITCubicSurfaces.TheoremB

/-!
# The hypotheses of Luna's lemma, and the étale slice

Blueprint M8.4 and M8.5: the actions are algebraic, the two orbits are closed, and `phi` is injective on
the orbit of the base point.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix Algebra
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-! ### The actions are algebraic -/

/-- Apply a linear map to the coefficients of a polynomial. -/
lemma exists_coeff_map {W A : Type u} [CommRing W] [Algebra k W] [CommRing A] [Algebra k A] {ι : Type*}
    (G : MvPolynomial ι W) (L : W →ₗ[k] A) : ∃ F : MvPolynomial ι A, ∀ z : ι → k,
      eval (fun i => algebraMap k A (z i)) F = L (eval (fun i => algebraMap k W (z i)) G) := by
  refine ⟨∑ μ ∈ G.support, monomial μ (L (G.coeff μ)), fun z => ?_⟩
  rw [map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h : ∀ (R : Type u) [CommRing R] [Algebra k R], ∏ i ∈ μ.support, (algebraMap k R (z i)) ^ μ i =
      algebraMap k R (∏ i ∈ μ.support, z i ^ μ i) := fun R _ _ => by
    rw [map_prod]; simp only [map_pow]
  rw [eval_monomial, Finsupp.prod, h, h, mul_comm, ← Algebra.smul_def, mul_comm, ← Algebra.smul_def, map_smul]

/-- `g · f` over any ring, for the form with coefficients `t`. -/
noncomputable def uSub {R : Type*} [CommRing R] (g : Fin 4 → Fin 4 → R) (t : Mon3 → R) :
    MvPolynomial (Fin 4) R :=
  ∑ m, C (t m) * ∏ j, (∑ i, C (g i j) * X i) ^ (m.1 j)

lemma map_uSub {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (g : Fin 4 → Fin 4 → R)
    (t : Mon3 → R) : MvPolynomial.map f (uSub g t) = uSub (fun i j => f (g i j)) (fun m => f (t m)) := by
  simp only [uSub, map_sum, map_mul, map_prod, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

lemma glAct_eq_uSub (g : Matrix (Fin 4) (Fin 4) k) (f : CubicForm k) : (glAct g f).1 = uSub g (coeffs f) := by
  change subst g f.1 = _
  conv_lhs => rw [← formOf_coeffs f]
  change subst g (∑ m : Mon3, monomial m.1 (coeffs f m)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hX : ∀ j, subst g (X j) = ∑ i, C (g i j) * X i := CubicGIT.subst_X g
  rw [monomial_eq, map_mul, algHom_C, algebraMap_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod]
  simp only [map_pow, hX]

variable (k) in
/-- The universal matrix, over any `k`-algebra. -/
noncomputable def uMat (W : Type u) [CommRing W] : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4) W) :=
  Matrix.of fun i j => X (i, j)

lemma eval_adj {W : Type u} [CommRing W] [Algebra k W] (ε : W →ₐ[k] k) (g : SL(4, k)) (i j : Fin 4) :
    ε (eval (fun ij => algebraMap k W ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)) ((uMat W).adjugate i j)) =
      (g⁻¹ : SL(4, k)).1 i j := by
  let e : MvPolynomial (Fin 4 × Fin 4) W →+* k := ε.toRingHom.comp
    (eval (fun ij => algebraMap k W ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)))
  have h1 : e.mapMatrix (uMat W) = g.1 := by
    ext i j
    change ε (eval _ (X (i, j))) = _
    rw [eval_X, AlgHom.commutes]; rfl
  have h2 := RingHom.map_adjugate e (uMat W)
  rw [h1] at h2
  have h3 := congrFun (congrFun h2 i) j
  rw [Matrix.SpecialLinearGroup.coe_inv]
  exact h3

/-- Evaluation at a group element and a point commutes with polynomials. -/
lemma eps_aeval {W : Type u} [CommRing W] [Algebra k W] {ι κ : Type*} (ε : W →ₐ[k] k) (z : κ → W)
    (U : ι → MvPolynomial κ W) (P : MvPolynomial ι k) :
    ε (eval z (aeval U P)) = eval (fun i => ε (eval z (U i))) P := by
  let e : MvPolynomial κ W →ₐ[k] k := ε.comp (aeval (R := W) (S₁ := W) z |>.restrictScalars k)
  have h : e.comp (aeval U) = aeval (fun i => ε (eval z (U i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    change ε (aeval z (U i)) = _
    rw [MvPolynomial.aeval_eq_eval]
  have h1 := DFunLike.congr_fun h P
  rw [MvPolynomial.aeval_eq_eval] at h1
  rw [← h1]
  change _ = ε (aeval z (aeval U P))
  rw [MvPolynomial.aeval_eq_eval]

lemma eval_uSub {W : Type u} [CommRing W] [Algebra k W] (ε : W →ₐ[k] k) (t : Mon3 → W) (g : SL(4, k))
    (f : CubicForm k) (ht : ∀ m, ε (t m) = coeffs f m) (m : Mon3) :
    ε (eval (fun ij => algebraMap k W ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2))
      ((uSub (fun i j => (uMat W).adjugate i j) (fun m => C (t m))).coeff m.1)) = coeffs (g⁻¹ • f) m := by
  let e : MvPolynomial (Fin 4 × Fin 4) W →+* k := ε.toRingHom.comp
    (eval (fun ij => algebraMap k W ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)))
  have h1 : coeffs (g⁻¹ • f) m = (uSub (fun i j => (g⁻¹ : SL(4, k)).1 i j) (coeffs f)).coeff m.1 :=
    congrArg (fun p : MvPolynomial (Fin 4) k => p.coeff m.1) (glAct_eq_uSub (g⁻¹ : SL(4, k)).1 f)
  have h2 := map_uSub e (fun i j => (uMat W).adjugate i j) (fun m => C (t m))
  have h3 : (fun i j => e ((uMat W).adjugate i j)) = fun i j => (g⁻¹ : SL(4, k)).1 i j := by
    funext i j; exact eval_adj ε g i j
  have h4 : (fun m => e (C (t m))) = coeffs f := by
    funext m
    change ε (eval _ (C (t m))) = _
    rw [eval_C, ht]
  rw [h3, h4] at h2
  rw [h1, ← h2, MvPolynomial.coeff_map]
  rfl

/-- The polynomial `P(g⁻¹ · f)` in `g` and `f`. -/
noncomputable def GA (P : MvPolynomial Mon3 k) : MvPolynomial (Fin 4 × Fin 4) (MvPolynomial Mon3 k) :=
  aeval (fun m : Mon3 => (uSub (fun i j => (uMat (MvPolynomial Mon3 k)).adjugate i j)
        (fun m => C (X m))).coeff m.1) P

lemma eval_GA (P : MvPolynomial Mon3 k) (g : SL(4, k)) (f : CubicForm k) :
    evalAt (eval (fun ij => algebraMap k (MvPolynomial Mon3 k) ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2))
      (GA P)) f = evalAt P (g⁻¹ • f) := by
  have h0 : ∀ Q : MvPolynomial Mon3 k, evalAt Q f = (aeval (coeffs f) : MvPolynomial Mon3 k →ₐ[k] k) Q := fun Q => by
    rw [MvPolynomial.aeval_eq_eval]; rfl
  rw [h0, GA, eps_aeval]
  have h1 := eval_uSub (aeval (coeffs f) : MvPolynomial Mon3 k →ₐ[k] k) X g f (fun m => aeval_X _ _)
  simp only [h1]
  rfl

variable [CharZero k] [IsAlgClosed k]

lemma regular_A (D : ChartData k) : IsRegularAction k D.ringA := by
  intro a
  obtain ⟨n, P, hPh, hP⟩ := a.2
  let L : MvPolynomial Mon3 k →ₗ[k] D.ringA :=
    { toFun := fun Q => ⟨_, D.mem_ringA (homogeneousComponent_isHomogeneous (n * D.d) Q)⟩
      map_add' := fun Q Q' => Subtype.ext (funext fun f => by
        change evalAt (homogeneousComponent (n * D.d) (Q + Q')) f.1 / evalAt D.I f.1 ^ n =
          evalAt (homogeneousComponent (n * D.d) Q) f.1 / evalAt D.I f.1 ^ n +
          evalAt (homogeneousComponent (n * D.d) Q') f.1 / evalAt D.I f.1 ^ n
        rw [map_add, evalAt, map_add, add_div]; rfl)
      map_smul' := fun r Q => Subtype.ext (funext fun f => by
        change evalAt (homogeneousComponent (n * D.d) (r • Q)) f.1 / evalAt D.I f.1 ^ n =
          r * (evalAt (homogeneousComponent (n * D.d) Q) f.1 / evalAt D.I f.1 ^ n)
        rw [map_smul, evalAt, smul_eval, mul_div_assoc]; rfl) }
  obtain ⟨F, hF⟩ := exists_coeff_map (GA P) L
  refine ⟨F, fun g => ?_⟩
  rw [hF]
  have hG := eval_GA P g
  obtain ⟨Q, hQh, hQ⟩ := ChartData.exists_poly_smul g⁻¹ hPh
  have hQG : eval (fun ij => algebraMap k (MvPolynomial Mon3 k) ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)) (GA P) = Q := by
    apply MvPolynomial.funext
    intro z
    have := (hG (formOf z)).trans (hQ (formOf z)).symm
    change eval (coeffs (formOf z)) _ = eval (coeffs (formOf z)) _ at this
    rwa [coeffs_formOf] at this
  rw [hQG]
  apply Subtype.ext; funext f
  change a.1 (g⁻¹ • f) = evalAt (homogeneousComponent (n * D.d) Q) f.1 / evalAt D.I f.1 ^ n
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hQh), ite_eq_left rfl, hQ,
    eq_div_iff (pow_ne_zero n f.2)]
  have := hP (g⁻¹ • f)
  rw [show evalAt D.I (g⁻¹ • f).1 = evalAt D.I f.1 from D.hinv _ _] at this
  exact this

lemma regular_B {D : ChartData k} (S : SliceData D) : IsRegularAction k (ringB S.θ) := by
  intro a
  obtain ⟨n, P, hP⟩ := a.2.1
  let W := ringC S.θ
  let qi : W := ⟨_, inv_mem (c := cY S.θ) (q := qY S.θ) qY_ne⟩
  let V : Idx → MvPolynomial (Fin 4 × Fin 4) W :=
    Sum.elim (fun ij => ∑ l, (uMat W).adjugate ij.1 l * C (gE l ij.2)) (fun x => C (sE x))
  let G : MvPolynomial (Fin 4 × Fin 4) W := aeval V P * C (qi ^ n)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (iθ S).toLinearMap
    (LinearMap.ker_eq_bot.mpr (Subalgebra.inclusion_injective ringB_le))
  obtain ⟨F, hF⟩ := exists_coeff_map G L
  refine ⟨F, fun g => ?_⟩
  rw [hF]
  have hG : eval (fun ij => algebraMap k W ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)) G = iθ S (g • a) := by
    apply Subtype.ext; funext p
    let ε : W →ₐ[k] k := evPt (ringC S.θ) p
    let e : MvPolynomial (Fin 4 × Fin 4) W →+* k := ε.toRingHom.comp
      (eval (fun ij => algebraMap k W ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)))
    have h1 : ∀ x, e (V x) = cY S.θ (g⁻¹ • p) x := by
      rintro (⟨i, j⟩ | x)
      · change e (∑ l, (uMat W).adjugate i l * C (gE l j)) = ((g⁻¹ : SL(4, k)).1 * p.1.1) i j
        rw [map_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul]
        congr 1
        · exact eval_adj ε g i l
        · change ε (eval _ (C (gE l j))) = _
          rw [eval_C]; rfl
      · change ε (eval _ (C (sE x))) = p.1.2 x
        rw [eval_C]; rfl
    change e (aeval V P * C (qi ^ n)) = a.1 (g⁻¹ • p)
    have h3 : e (aeval V P) = eval (cY S.θ (g⁻¹ • p)) P := by
      refine (eps_aeval ε _ V P).trans ?_
      congr 2
      funext x; exact h1 x
    rw [map_mul, h3, ← hP]
    have h4 : e (C (qi ^ n)) = ((eval (cY S.θ p) (qY S.θ))⁻¹) ^ n := by
      change ε (eval _ (C (qi ^ n))) = _
      rw [eval_C]; rfl
    have h5 : eval (cY S.θ (g⁻¹ • p)) (qY S.θ) = eval (cY S.θ p) (qY S.θ) := by
      rw [eval_qY_pt, eval_qY_pt, smul_fst, smul_snd, Matrix.det_mul, (g⁻¹).2, one_mul]
    rw [h4, h5, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n (qY_ne p))]
  rw [hG]
  exact (DFunLike.congr_fun hL (g • a)).symm

/-! ### Closed orbits -/

variable {D : ChartData k} (S : SliceData D)

lemma evPt_smul_A (g : SL(4, k)) (x : D.XI) (a : D.ringA) : evPt D.ringA x (g • a) = a.1 (g⁻¹ • x) := rfl

lemma comp_phi (p : Yp S.θ) : (evPt (ringB S.θ) p).comp (phi S) = evPt D.ringA (S.xp p) := rfl

lemma closed_A : PointOrbitClosed ((evPt (ringB S.θ) (p₀ S)).comp (phi S)) := by
  rw [comp_phi, xp_p₀]
  intro z hz
  obtain ⟨f, rfl⟩ := D.ringA_exists_pt z
  have hss : Semistable f.1 := ⟨D.d, D.I, D.hd, D.hI, D.hinv, f.2⟩
  obtain ⟨g, c, h⟩ := f₀_closedOrbit f.1 hss (by
    intro e P hP hv
    have hPd : (P ^ D.d).IsHomogeneous (e * D.d) := hP.pow D.d
    have h1 := hz ⟨_, D.mem_ringA hPd⟩ (fun g => by
      change evalAt (P ^ D.d) (g⁻¹ • f₀) / _ = 0
      have h2 := hv g⁻¹
      rw [evalAt] at h2 ⊢
      rw [map_pow, h2, zero_pow D.hd.ne', zero_div])
    change evalAt (P ^ D.d) f.1 / evalAt D.I f.1 ^ e = 0 at h1
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero e f.2), evalAt, map_pow] at h1
    exact pow_eq_zero_iff D.hd.ne' |>.mp h1)
  refine ⟨g⁻¹, fun a => ?_⟩
  rw [evPt_smul_A, inv_inv, evPt_apply]
  exact D.ringA_scale a (g • D.x₀) f c.ne_zero h

omit [CharZero k] [IsAlgClosed k] in
lemma sliceAt_eq_wF (s : Fin 3 ⊕ Fin 3 → k) : (sliceAt s).1 = (f₀ : CubicForm k).1 + wF 0 s := by
  simp [sliceAt, sliceForm, f₀, wF]

omit [IsAlgClosed k] in
lemma sliceAt_injective {s : Fin 3 ⊕ Fin 3 → k} (h : sliceAt s = f₀) : s = 0 := by
  have h1 : wF 0 s = 0 := by
    have := sliceAt_eq_wF s
    rw [h] at this; exact left_eq_add.mp this
  have := (lie_stab 0 s 0 (fun m => by rw [h1]; simp)).1
  exact funext this

/-- The coefficients of `g · (F_s - f₀)`. -/
noncomputable def Hf {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k} (m : Mon3) : ringC θ :=
  Kf m - (uForm (R := ringC θ) gE 0).coeff m.1

omit [CharZero k] [IsAlgClosed k] in
lemma Hf_apply {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k} (m : Mon3) (p : Yp θ) : (Hf m : ringC θ).1 p =
    coeffs (glAct p.1.1 (sliceAt p.1.2)) m - coeffs (glAct p.1.1 f₀) m := by
  change (Kf m : ringC θ).1 p - evPt (ringC θ) p ((uForm (R := ringC θ) gE 0).coeff m.1) = _
  rw [Kf_apply]
  congr 1
  rw [← show sliceAt (0 : Fin 3 ⊕ Fin 3 → k) = f₀ from sliceForm_zero, coeffs, glAct_sliceAt, ← AlgHom.coe_toRingHom, ← MvPolynomial.coeff_map, map_uForm]
  congr 2

omit [IsAlgClosed k] in
lemma rel_f₀ {p p' : Matrix (Fin 4) (Fin 4) k × (Fin 3 ⊕ Fin 3 → k)} (h : Rel p p') : ∃ d : k, d ≠ 0 ∧
    p.1.det ^ 2 = d ^ 8 * p'.1.det ^ 2 ∧ glAct p.1 f₀ = d ^ 3 • glAct p'.1 f₀ ∧
    glAct p.1 (sliceAt p.2) = d ^ 3 • glAct p'.1 (sliceAt p'.2) := by
  obtain ⟨d, σ, a, hd, ha, h1, h2⟩ := h
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · rw [h1, Matrix.det_mul, mul_pow, det_dhMat_sq d σ a ha, mul_comm]
  · rw [h1, glAct_mul, smul_glAct, glAct_smul]
    congr 2
    exact Subtype.ext (subst_hMat_f₀ σ a ha)
  · rw [h1, h2, glAct_mul, smul_glAct, glAct_smul]
    congr 2
    exact Subtype.ext (slice_equivariant σ a ha p.2)

/-- `H_m⁸ / det⁶`, a function on `Y`. -/
noncomputable def HB (θ : MvPolynomial (Fin 3 ⊕ Fin 3) k) (m : Mon3) : ringB θ :=
  ⟨fun p => (Hf m : ringC θ).1 p ^ 8 * (p.1.1.det)⁻¹ ^ 6,
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Hf m).2 8) (Subalgebra.pow_mem _ detInv_mem 6),
    fun p p' h => by
      obtain ⟨d, hd, h1, h2, h3⟩ := rel_f₀ h
      have e : (p.1.1.det)⁻¹ ^ 6 = (d ^ 24)⁻¹ * (p'.1.1.det)⁻¹ ^ 6 := by
        rw [inv_pow, inv_pow, show p.1.1.det ^ 6 = (p.1.1.det ^ 2) ^ 3 by ring, h1, ← mul_inv]; ring
      have hd' := pow_ne_zero 24 hd
      change (Hf m : ringC θ).1 p ^ 8 * (p.1.1.det)⁻¹ ^ 6 = (Hf m : ringC θ).1 p' ^ 8 * (p'.1.1.det)⁻¹ ^ 6
      rw [Hf_apply, Hf_apply, h2, h3, coeffs_smul, coeffs_smul, e]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp⟩

lemma glAct_injective {g : Matrix (Fin 4) (Fin 4) k} (hg : g.det ≠ 0) {f f' : CubicForm k}
    (h : glAct g f = glAct g f') : f = f' := by
  have := congrArg (glAct g⁻¹) h
  rwa [← glAct_mul, ← glAct_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), glAct_one,
    glAct_one] at this

lemma sliceAct_zero (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) : sliceAct σ a 0 = 0 := by
  funext x; rcases x with i | i <;> simp [sliceAct]

lemma closed_B : PointOrbitClosed (evPt (ringB S.θ) (p₀ S)) := by
  intro z hz
  obtain ⟨p, rfl⟩ := ringB_exists_pt S.hinv z
  have hs : p.1.2 = 0 := by
    apply sliceAt_injective
    refine glAct_injective p.2.1 (coeffs_injective (funext fun m => ?_))
    have h1 := hz (HB S.θ m) (fun g => by
      change (Hf m : ringC S.θ).1 (g⁻¹ • p₀ S) ^ 8 * _ = 0
      rw [Hf_apply]
      change (coeffs (glAct _ (sliceAt 0)) m - _) ^ 8 * _ = 0
      rw [sliceAt_zero]
      change (coeffs (glAct (g⁻¹ • p₀ S).1.1 f₀) m - coeffs (glAct (g⁻¹ • p₀ S).1.1 f₀) m) ^ 8 * _ = 0
      rw [sub_self]; ring)
    change (Hf m : ringC S.θ).1 p ^ 8 * (p.1.1.det)⁻¹ ^ 6 = 0 at h1
    rw [mul_eq_zero, or_iff_left (pow_ne_zero 6 (inv_ne_zero p.2.1)), pow_eq_zero_iff (by norm_num),
      Hf_apply, sub_eq_zero] at h1
    exact h1
  obtain ⟨c, g, hc, -, hg⟩ := exists_SL p.2.1
  refine ⟨g⁻¹, fun a => ?_⟩
  change a.1 p = a.1 ((g⁻¹)⁻¹ • p₀ S)
  rw [inv_inv]
  refine a.2.2 _ _ ⟨c, 1, 1, hc, by simp, ?_, ?_⟩
  · change p.1.1 = (g : Matrix (Fin 4) (Fin 4) k) * 1 * _
    rw [hMat_one, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, ← hg]
  · change (0 : Fin 3 ⊕ Fin 3 → k) = _
    rw [hs, sliceAct_zero]

/-- Functions on the chart separate points of projective space. -/
lemma ringA_sep {f f' : D.XI} (h : ∀ a : D.ringA, a.1 f = a.1 f') : ∃ c : k, c ≠ 0 ∧ f.1 = c • f'.1 := by
  obtain ⟨m, hm⟩ := D.exists_T_ne_zero (evPt D.ringA f)
  have hT : ∀ (f : D.XI) j, (D.T m j).1 f = coeffs f.1 j * (coeffs f.1 m ^ (D.d - 1) / evalAt D.I f.1) := by
    intro f j; rw [ChartData.T_apply, mul_div_assoc]
  have h1 : ∀ j, _ = _ := fun j => (hT f j).symm.trans ((h (D.T m j)).trans (hT f' j))
  have hα : coeffs f.1 m ^ (D.d - 1) / evalAt D.I f.1 ≠ 0 := fun h0 => hm (by rw [evPt_apply, hT, h0, mul_zero])
  have hβ : coeffs f'.1 m ^ (D.d - 1) / evalAt D.I f'.1 ≠ 0 := fun h0 => hm (by
    rw [evPt_apply, h, hT, h0, mul_zero])
  refine ⟨(coeffs f'.1 m ^ (D.d - 1) / evalAt D.I f'.1) / (coeffs f.1 m ^ (D.d - 1) / evalAt D.I f.1),
    div_ne_zero hβ hα, coeffs_injective (funext fun j => ?_)⟩
  rw [coeffs_smul, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hα, h1, mul_comm]

/-- Equal forms `g · f₀ = c g' · f₀` give equal points of `Y`. -/
lemma rel_of_stab {g g' : Matrix (Fin 4) (Fin 4) k} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : k} (hc : c ≠ 0)
    (h : glAct g f₀ = c • glAct g' (f₀ : CubicForm k)) : ∃ (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k),
      d ≠ 0 ∧ ∏ i, a i = 1 ∧ g = g' * (d • hMat σ a) := by
  have hu' := isUnit_iff_ne_zero.mpr hg'
  have h1 : glAct (g'⁻¹ * g) f₀ = c • (f₀ : CubicForm k) := by
    rw [glAct_mul, h, glAct_smul, ← glAct_mul, Matrix.nonsing_inv_mul _ hu', glAct_one]
  obtain ⟨d, σ, a, hd, ha, e⟩ := (thmC_stab (g'⁻¹ * g) (by
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hu').mul (isUnit_iff_ne_zero.mpr hg))).mp
    ⟨c, hc, by rw [C_mul']; exact congrArg Subtype.val h1⟩
  exact ⟨d, σ, a, hd, ha, by rw [← e, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.one_mul]⟩

lemma phi_inj_orbit (g g' : SL(4, k))
    (h : ∀ a : D.ringA, evPt (ringB S.θ) (p₀ S) (g • phi S a) = evPt (ringB S.θ) (p₀ S) (g' • phi S a))
    (b : ringB S.θ) : evPt (ringB S.θ) (p₀ S) (g • b) = evPt (ringB S.θ) (p₀ S) (g' • b) := by
  have h1 : ∀ a : D.ringA, a.1 (g⁻¹ • D.x₀) = a.1 (g'⁻¹ • D.x₀) := fun a => by
    have := h a
    rw [← phi_smul, ← phi_smul] at this
    change (g • a).1 (S.xp (p₀ S)) = (g' • a).1 (S.xp (p₀ S)) at this
    rwa [xp_p₀] at this
  obtain ⟨c, hc, e⟩ := ringA_sep h1
  obtain ⟨d, σ, a, hd, ha, e'⟩ := rel_of_stab (g := (g⁻¹ : SL(4, k)).1) (g' := (g'⁻¹ : SL(4, k)).1)
    (by rw [(g⁻¹).2]; exact one_ne_zero) (by rw [(g'⁻¹).2]; exact one_ne_zero) hc e
  refine b.2.2 _ _ ⟨d, σ, a, hd, ha, ?_, ?_⟩
  · change (g⁻¹ : SL(4, k)).1 * 1 = (g'⁻¹ : SL(4, k)).1 * 1 * _
    rw [Matrix.mul_one, Matrix.mul_one, e']
  · exact (sliceAct_zero σ a).symm

/-- The conclusion of Luna's lemma. -/
def EtaleSliceAt {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [MulSemiringAction SL(4, k) A] [MulSemiringAction SL(4, k) B]
    [SMulCommClass SL(4, k) k A] [SMulCommClass SL(4, k) k B]
    (φ : A →ₐ[k] B) (hφ : ∀ (g : SL(4, k)) (a : A), φ (g • a) = g • φ a) (y : B →ₐ[k] k)
    (θ : FixedPoints.subalgebra k B SL(4, k)) : Prop :=
  y θ.1 ≠ 0 ∧
      ((algebraMap _ (Localization.Away θ)).comp (invMap φ hφ).toRingHom).Etale ∧
      CategoryTheory.IsPushout
        (CommRingCat.ofHom (FixedPoints.subalgebra k A SL(4, k)).val.toRingHom)
        (CommRingCat.ofHom ((algebraMap _ (Localization.Away θ)).comp (invMap φ hφ).toRingHom))
        (CommRingCat.ofHom ((algebraMap B (Localization.Away
          ((FixedPoints.subalgebra k B SL(4, k)).val.toRingHom θ))).comp φ.toRingHom))
        (CommRingCat.ofHom (Localization.awayMap
          (FixedPoints.subalgebra k B SL(4, k)).val.toRingHom θ))

/-- **The étale slice**, in the form given by Luna's lemma. -/
theorem etale_slice : ∃ θ' : FixedPoints.subalgebra k (ringB S.θ) SL(4, k),
    EtaleSliceAt (phi S) (phi_smul S) (evPt _ (p₀ S)) θ' := by
  haveI := ringB_smooth S.hinv
  exact luna_fundamental_lemma k D.ringA (ringB S.θ) (regular_A D) (regular_B S) (phi S) (phi_smul S)
    (evPt _ (p₀ S)) (phi_etaleAt S) (closed_B S) (closed_A S) (phi_inj_orbit S)

end CubicGIT
