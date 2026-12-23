import GITCubicSurfaces.Luna.Homog

/-!
# The model over `θ ≠ 0`, and the map to the chart

Blueprint M8.3, end. `ringB θ` is the localization of `ringB 1` at `θ`. The map `phi` sends a function
`F` on the chart to `(g, s) ↦ F(g · F_s)`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix Algebra
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- A shrinking of the slice on which `I(F_s) ≠ 0`. -/
structure SliceData (D : ChartData k) where
  θ : MvPolynomial (Fin 3 ⊕ Fin 3) k
  hinv : HInvariant θ
  h0 : eval 0 θ ≠ 0
  hdiv : ∃ R : MvPolynomial (Fin 3 ⊕ Fin 3) k, ∀ s, eval s θ = evalAt D.I (sliceAt s) * eval s R

/-! ### Localization -/

section Loc
variable {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k}

/-- `Y_θ ⊆ Y`. -/
def ιp (p : Yp θ) : Y1 k := ⟨p.1, p.2.1, by simp⟩

lemma theta_rel (hθ : HInvariant θ) {p p' : Matrix (Fin 4) (Fin 4) k × (Fin 3 ⊕ Fin 3 → k)}
    (h : Rel p p') : eval p.2 θ = eval p'.2 θ := by
  obtain ⟨d, σ, a, -, ha, -, h2⟩ := h
  rw [h2, hθ σ a ha]

lemma restr_mem {F : Y1 k → k} (hF : F ∈ C1 k) : (fun p : Yp θ => F (ιp p)) ∈ ringC θ := by
  refine ringC_comp (ringC θ) ιp (fun i j => entry_mem i j) (fun i => coord_mem i) detInv_mem ?_ hF
  simp only [map_one, inv_one]; exact Subalgebra.one_mem _

variable (θ) in
/-- Restriction of functions. -/
noncomputable def ρC : C1 k →ₐ[k] ringC θ :=
  AlgHom.mk' ⟨⟨⟨fun F => ⟨fun p => F.1 (ιp p), restr_mem F.2⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
    fun _ _ => rfl

variable (θ) in
/-- Restriction of functions. -/
noncomputable def ρB : B1 k →ₐ[k] ringB θ :=
  AlgHom.mk' ⟨⟨⟨fun F => ⟨fun p => F.1 (ιp p), restr_mem F.2.1, fun _ _ h => F.2.2 _ _ h⟩, rfl⟩,
    fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ fun _ _ => rfl

/-- `θ` as a function on `Y`. -/
noncomputable def θB (hθ : HInvariant θ) : B1 k :=
  ⟨fun p => eval p.1.2 θ, wpoly_mem θ, fun _ _ h => theta_rel hθ h⟩

lemma isLocalization_ρB (hθ : HInvariant θ) :
    letI := (ρB θ).toRingHom.toAlgebra
    IsLocalization.Away (θB hθ) (ringB θ) := by
  letI := (ρB θ).toRingHom.toAlgebra
  have ha : ∀ (F : B1 k) (p : Yp θ), (algebraMap (B1 k) (ringB θ) F).1 p = F.1 (ιp p) := fun F p => rfl
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine IsUnit.of_mul_eq_one ((⟨_, thetaInv_mem, fun _ _ h => by rw [theta_rel hθ h]⟩ : ringB θ) ^ n)
      (Subtype.ext (funext fun p => ?_))
    change (eval p.1.2 θ) ^ n * ((eval p.1.2 θ)⁻¹) ^ n = 1
    rw [← mul_pow, mul_inv_cancel₀ p.2.2, one_pow]
  · rintro ⟨F, ⟨n, P, hP⟩, hF⟩
    -- `θ · P / detⁿ`
    have h1 : (fun p : Y1 k => eval p.1.2 θ * (eval (cY _ p) P * (p.1.1.det)⁻¹ ^ n)) ∈ C1 k :=
      Subalgebra.mul_mem _ (wpoly_mem θ) (Subalgebra.mul_mem _ (poly_mem P) (Subalgebra.pow_mem _ detInv_mem n))
    have h2 : ∀ (p : Y1 k) (hp : eval p.1.2 θ ≠ 0),
        eval p.1.2 θ * (eval (cY _ p) P * (p.1.1.det)⁻¹ ^ n) =
          F ⟨p.1, p.2.1, hp⟩ * eval p.1.2 θ ^ (n + 1) := by
      intro p hp
      have := hP ⟨p.1, p.2.1, hp⟩
      rw [eval_qY_pt] at this
      have e : eval (cY _ p) P = F ⟨p.1, p.2.1, hp⟩ * (p.1.1.det * eval p.1.2 θ) ^ n := this.symm
      rw [e, mul_pow, inv_pow]
      have := pow_ne_zero n p.2.1
      field_simp
      ring
    refine ⟨⟨⟨_, h1, fun p p' h => ?_⟩, ⟨θB hθ ^ (n + 1), n + 1, rfl⟩⟩, Subtype.ext (funext fun p => ?_)⟩
    · by_cases hp : eval p.1.2 θ = 0
      · rw [hp, ← theta_rel hθ h, hp, zero_mul, zero_mul]
      · have hp' : eval p'.1.2 θ ≠ 0 := by rwa [← theta_rel hθ h]
        rw [h2 p hp, h2 p' hp', hF ⟨p.1, p.2.1, hp⟩ ⟨p'.1, p'.2.1, hp'⟩ h, theta_rel hθ h]
    · exact (h2 (ιp p) p.2.2).symm
  · intro F G h
    refine ⟨⟨θB hθ, 1, pow_one _⟩, Subtype.ext (funext fun p => ?_)⟩
    change eval p.1.2 θ * F.1 p = eval p.1.2 θ * G.1 p
    by_cases hp : eval p.1.2 θ = 0
    · rw [hp, zero_mul, zero_mul]
    · congr 1
      exact congrFun (congrArg Subtype.val h) ⟨p.1, p.2.1, hp⟩

lemma ringB_ext (hθ : HInvariant θ) {R : Type u} [CommRing R] [Algebra k R] {Φ Ψ : ringB θ →ₐ[k] R}
    (h : Φ.comp (ρB θ) = Ψ.comp (ρB θ)) : Φ = Ψ := by
  letI := (ρB θ).toRingHom.toAlgebra
  haveI := isLocalization_ρB hθ
  have h2 : Φ.toRingHom = Ψ.toRingHom := IsLocalization.ringHom_ext (.powers (θB hθ))
    (RingHom.ext fun P => DFunLike.congr_fun h P)
  exact AlgHom.ext fun F => DFunLike.congr_fun h2 F

variable [CharZero k] [IsAlgClosed k]

lemma ringB_smooth (hθ : HInvariant θ) : Algebra.Smooth k (ringB θ) := by
  letI := (ρB θ).toRingHom.toAlgebra
  haveI := isLocalization_ρB hθ
  haveI : IsScalarTower k (B1 k) (ringB θ) := .of_algebraMap_eq fun r => ((ρB θ).commutes r).symm
  haveI : Algebra.Smooth (B1 k) (ringB θ) := Algebra.Smooth.of_isLocalization_Away (θB hθ)
  exact Algebra.Smooth.comp k (B1 k) (ringB θ)

lemma ringB_exists_pt (hθ : HInvariant θ) (x : ringB θ →ₐ[k] k) : ∃ p, x = evPt _ p := by
  obtain ⟨p, hp⟩ := B1_exists_pt (x.comp (ρB θ))
  have hu : eval p.1.2 θ ≠ 0 := by
    have h1 : x (ρB θ (θB hθ)) = eval p.1.2 θ := DFunLike.congr_fun hp (θB hθ)
    rw [← h1]
    letI := (ρB θ).toRingHom.toAlgebra
    haveI := isLocalization_ρB hθ
    exact ((IsLocalization.Away.algebraMap_isUnit (S := ringB θ) (θB hθ)).map x).ne_zero
  exact ⟨⟨p.1, p.2.1, hu⟩, ringB_ext hθ hp⟩

end Loc

/-! ### The map `phi` -/

section Phi

/-- The universal form `g · F_s`, over any ring. -/
noncomputable def uForm {R : Type*} [CommRing R] (g : Fin 4 → Fin 4 → R) (s : Fin 3 ⊕ Fin 3 → R) :
    MvPolynomial (Fin 4) R :=
  let l : Fin 4 → MvPolynomial (Fin 4) R := fun j => ∑ i, C (g i j) * X i
  l 0 * l 1 * l 2 + l 3 ^ 3 +
    ∑ i : Fin 3, (C (s (.inl i)) * l i.castSucc ^ 3 + C (s (.inr i)) * (l i.castSucc ^ 2 * l 3))

lemma map_uForm {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (g : Fin 4 → Fin 4 → R)
    (s : Fin 3 ⊕ Fin 3 → R) :
    MvPolynomial.map f (uForm g s) = uForm (fun i j => f (g i j)) (fun x => f (s x)) := by
  simp only [uForm, map_add, map_mul, map_pow, map_sum, MvPolynomial.map_C, MvPolynomial.map_X]

lemma glAct_sliceAt (g : Matrix (Fin 4) (Fin 4) k) (s : Fin 3 ⊕ Fin 3 → k) :
    (glAct g (sliceAt s)).1 = uForm g s := by
  change subst g (sliceAt s).1 = _
  simp only [sliceAt, sliceForm, uForm, map_add, map_mul, map_pow, map_sum, algHom_C,
    algebraMap_eq]
  have hX : ∀ j, subst g (X j) = ∑ i, C (g i j) * X i := CubicGIT.subst_X g
  rw [hX 0, hX 1, hX 2, hX 3]
  have h2 : ∀ i : Fin 3, subst g (X i.castSucc) = ∑ j, C (g j i.castSucc) * X j := fun i => hX _
  refine congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [h2 i]

variable {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k}

/-- The coordinate functions `g_ij` and `s_x`. -/
noncomputable def gE (i j : Fin 4) : ringC θ := ⟨_, entry_mem i j⟩
noncomputable def sE (x : Fin 3 ⊕ Fin 3) : ringC θ := ⟨_, coord_mem x⟩

/-- The coefficients of `g · F_s` as functions. -/
noncomputable def Kf (m : Mon3) : ringC θ := (uForm (R := ringC θ) gE sE).coeff m.1

lemma Kf_apply (m : Mon3) (p : Yp θ) : (Kf m : ringC θ).1 p = coeffs (glAct p.1.1 (sliceAt p.1.2)) m := by
  change evPt (ringC θ) p ((uForm (R := ringC θ) gE sE).coeff m.1) = _
  rw [coeffs, glAct_sliceAt, ← AlgHom.coe_toRingHom, ← MvPolynomial.coeff_map, map_uForm]
  rfl

variable [CharZero k] [IsAlgClosed k] {D : ChartData k} (S : SliceData D)

lemma SliceData.ne (p : Yp S.θ) : evalAt D.I (glAct p.1.1 (sliceAt p.1.2)) ≠ 0 := by
  refine evalAt_glAct_ne D.hI D.hinv p.2.1 fun h => p.2.2 ?_
  obtain ⟨R, hR⟩ := S.hdiv
  rw [hR, h, zero_mul]

/-- `(g, s) ↦ g · F_s`. -/
noncomputable def SliceData.xp (p : Yp S.θ) : D.XI := ⟨glAct p.1.1 (sliceAt p.1.2), S.ne p⟩

lemma evalAt_mem (P : MvPolynomial Mon3 k) :
    (fun p : Yp S.θ => evalAt P (S.xp p).1) ∈ ringC S.θ :=
  eval_mem _ (fun p : Yp S.θ => coeffs (S.xp p).1) (fun m => by
    have := (Kf m : ringC S.θ).2
    convert this using 1
    funext p; exact (Kf_apply m p).symm) P

lemma Iinv_mem : (fun p : Yp S.θ => (evalAt D.I (S.xp p).1)⁻¹) ∈ ringC S.θ := by
  obtain ⟨R, hR⟩ := S.hdiv
  have h1 : (fun p : Yp S.θ => evalAt D.I (S.xp p).1 ^ 3 * ((p.1.1.det)⁻¹ ^ (3 * D.d) *
      ((eval p.1.2 S.θ)⁻¹ * eval p.1.2 R) ^ 4)) ∈ ringC S.θ :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (evalAt_mem S D.I) 3)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ detInv_mem _)
        (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ thetaInv_mem (wpoly_mem R)) 4))
  convert h1 using 1
  funext p
  have e := evalAt_glAct D.hI D.hinv p.2.1 (sliceAt p.1.2)
  have h0 := S.ne p
  have hθ := p.2.2
  have hd := pow_ne_zero (3 * D.d) p.2.1
  have hr := hR p.1.2
  have hs : evalAt D.I (sliceAt p.1.2) ≠ 0 := fun h => hθ (by rw [hr, h, zero_mul])
  have hR0 : eval p.1.2 R ≠ 0 := fun h => hθ (by rw [hr, h, mul_zero])
  change (evalAt D.I (glAct p.1.1 (sliceAt p.1.2)))⁻¹ = evalAt D.I (glAct p.1.1 (sliceAt p.1.2)) ^ 3 * _
  rw [hr]
  refine inv_eq_of_mul_eq_one_left ?_
  have : ∀ a : k, a ^ 3 * ((p.1.1.det)⁻¹ ^ (3 * D.d) *
      ((evalAt D.I (sliceAt p.1.2) * eval p.1.2 R)⁻¹ * eval p.1.2 R) ^ 4) * a =
      a ^ 4 * ((p.1.1.det ^ (3 * D.d))⁻¹ * (evalAt D.I (sliceAt p.1.2) ^ 4)⁻¹) := by
    intro a; rw [inv_pow]; field_simp
  rw [this, e]
  field_simp

lemma xp_rel {p p' : Yp S.θ} (h : Rel p.1 p'.1) : ∃ c : k, c ≠ 0 ∧ (S.xp p).1 = c • (S.xp p').1 := by
  obtain ⟨d, σ, a, hd, ha, h1, h2⟩ := h
  refine ⟨d ^ 3, pow_ne_zero 3 hd, ?_⟩
  have h3 : glAct (hMat σ a) (sliceAt p.1.2) = sliceAt (sliceAct σ a p.1.2) :=
    Subtype.ext (slice_equivariant σ a ha p.1.2)
  change glAct p.1.1 (sliceAt p.1.2) = d ^ 3 • glAct p'.1.1 (sliceAt p'.1.2)
  rw [h1, h2, glAct_mul, smul_glAct, h3, glAct_smul]

/-- `φ : F ↦ ((g, s) ↦ F(g · F_s))`. -/
noncomputable def phi : D.ringA →ₐ[k] ringB S.θ :=
  AlgHom.mk' ⟨⟨⟨fun F => ⟨fun p => F.1 (S.xp p), by
    obtain ⟨n, P, hPh, hP⟩ := F.2
    have h1 := Subalgebra.mul_mem _ (evalAt_mem S P) (Subalgebra.pow_mem _ (Iinv_mem S) n)
    convert h1 using 1
    funext p
    change _ = evalAt P (S.xp p).1 * ((evalAt D.I (S.xp p).1)⁻¹) ^ n
    rw [← hP, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n (S.xp p).2)],
    fun p p' h => by
      obtain ⟨c, hc, e⟩ := xp_rel S h
      exact D.ringA_scale F _ _ hc e⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ fun _ _ => rfl

lemma phi_apply (F : D.ringA) (p : Yp S.θ) : (phi S F).1 p = F.1 (S.xp p) := rfl

lemma xp_smul (g : SL(4, k)) (p : Yp S.θ) : S.xp (g • p) = g • S.xp p :=
  Subtype.ext (glAct_mul _ _ _)

lemma phi_smul (g : SL(4, k)) (F : D.ringA) : phi S (g • F) = g • phi S F :=
  Subtype.ext (funext fun p => by
    change F.1 (g⁻¹ • S.xp p) = F.1 (S.xp (g⁻¹ • p))
    rw [xp_smul])

/-- The base point `(1, 0)`. -/
def p₀ : Yp S.θ := ⟨(1, 0), by simp, S.h0⟩

lemma sliceAt_zero : sliceAt (0 : Fin 3 ⊕ Fin 3 → k) = f₀ := sliceForm_zero

lemma xp_p₀ : S.xp (p₀ S) = D.x₀ := Subtype.ext (by
  change glAct 1 (sliceAt 0) = f₀
  rw [glAct_one, sliceAt_zero])

end Phi

end CubicGIT
