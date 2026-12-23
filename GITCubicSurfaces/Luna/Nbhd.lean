import GITCubicSurfaces.Luna.InvRings

/-!
# The étale slice: the neighbourhood `W°` and the map `ψ`

Blueprint M8.6. `Nbhd D` collects the choices made in the proof of Thm. `explicitslice`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-! ### Choice of the first neighbourhood -/

lemma eval_aeval_poly {K : Type*} [CommRing K] {ι κ : Type*} (s : ι → K) (g : κ → MvPolynomial ι K)
    (Q : MvPolynomial κ K) : eval s (aeval g Q) = eval (fun m => eval s (g m)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

/-- Localizing at `t`, and then at `θ'` with `θ' tⁿ = P`, is localizing at `t P`. -/
lemma exists_loc_equiv {R M : Type u} [CommRing R] [CommRing M] (j : R →+* M) (t P : R)
    (h1 : IsUnit (j t)) (h2 : ∀ F, ∃ (n : ℕ) (Q : R), F * j t ^ n = j Q)
    (h3 : ∀ Q Q', j Q = j Q' → t * Q = t * Q') (θ' : M) (h : ∃ n : ℕ, θ' * j t ^ n = j P) :
    ∃ e : Localization.Away θ' ≃+* Localization.Away (t * P),
      ∀ r : R, e (algebraMap _ _ (j r)) = algebraMap _ _ r := by
  letI := j.toAlgebra
  haveI : IsLocalization.Away t M := by
    refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      change IsUnit (j (t ^ n)); rw [map_pow]; exact h1.pow n
    · intro F
      obtain ⟨n, Q, e⟩ := h2 F
      exact ⟨⟨Q, ⟨t ^ n, n, rfl⟩⟩, by rw [← map_pow] at e; exact e⟩
    · intro Q Q' e
      exact ⟨⟨t, 1, pow_one _⟩, h3 Q Q' e⟩
  have h2 : Associated (algebraMap R M P) θ' := by
    obtain ⟨n, h⟩ := h
    exact Associated.symm ⟨(h1.pow n).unit, h⟩
  haveI : IsLocalization.Away (t * P) (Localization.Away θ') :=
    IsLocalization.Away.mul_of_associated (S := M) t P θ' h2
  let e : Localization.Away θ' ≃ₐ[R] Localization.Away (t * P) := IsLocalization.algEquiv (.powers (t * P)) _ _
  exact ⟨e.toRingEquiv, fun r => (congrArg e (IsScalarTower.algebraMap_apply R M _ r).symm).trans (e.commutes r)⟩

section Choice
variable (D : ChartData k)

/-- `I(F_s)` as a polynomial in `s`. -/
noncomputable def RI : MvPolynomial (Fin 3 ⊕ Fin 3) k :=
  aeval (fun m : Mon3 => (uForm (R := MvPolynomial (Fin 3 ⊕ Fin 3) k)
    (fun i j => C ((1 : Matrix (Fin 4) (Fin 4) k) i j)) X).coeff m.1) D.I

omit [CharZero k] [IsAlgClosed k] in
lemma eval_RI (s : Fin 3 ⊕ Fin 3 → k) : eval s (RI D) = evalAt D.I (sliceAt s) := by
  rw [RI, eval_aeval_poly, evalAt]
  refine congrArg (fun z => eval z D.I) (_root_.funext fun m => ?_)
  rw [← MvPolynomial.coeff_map, map_uForm]
  conv_rhs => rw [← glAct_one (sliceAt s), glAct_sliceAt]
  refine congrArg (fun q : MvPolynomial (Fin 4) k => q.coeff m.1) (congrArg₂ uForm ?_ ?_)
  · funext i j; exact eval_C _
  · funext x; exact eval_X _

lemma RI_inv (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1) (s : Fin 3 ⊕ Fin 3 → k) :
    eval (sliceAct σ a s) (RI D) ^ 8 = eval s (RI D) ^ 8 := by
  have hdet : (hMat σ a).det ^ 2 = 1 := by
    have := det_dhMat_sq (1 : k) σ a ha
    rwa [one_smul, one_pow] at this
  have hg : (hMat σ a).det ≠ 0 := fun h => by rw [h] at hdet; simp at hdet
  have h3 : glAct (hMat σ a) (sliceAt s) = sliceAt (sliceAct σ a s) :=
    Subtype.ext (slice_equivariant σ a ha s)
  have h := evalAt_glAct D.hI D.hinv hg (sliceAt s)
  rw [h3] at h
  rw [eval_RI, eval_RI]
  calc _ = (evalAt D.I (sliceAt (sliceAct σ a s)) ^ 4) ^ 2 := by ring
    _ = ((hMat σ a).det ^ 2) ^ (3 * D.d) * evalAt D.I (sliceAt s) ^ 8 := by rw [h]; ring
    _ = _ := by rw [hdet, one_pow, one_mul]

/-- The slice data given by an invariant `θ₀` with `θ₀(0) ≠ 0`. -/
noncomputable def SliceData.ofInv {θ₀ : MvPolynomial (Fin 3 ⊕ Fin 3) k} (h : HInvariant θ₀) (h0 : eval 0 θ₀ ≠ 0) :
    SliceData D where
  θ := θ₀ * RI D ^ 8
  hinv σ a ha s := by rw [map_mul, map_mul, map_pow, map_pow, h σ a ha, RI_inv D σ a ha]
  h0 := by
    rw [map_mul, map_pow, eval_RI, sliceAt_zero]
    exact mul_ne_zero h0 (pow_ne_zero _ D.h₀)
  hdiv := ⟨θ₀ * RI D ^ 7, fun s => by rw [map_mul, map_mul, map_pow, map_pow, ← eval_RI]; ring⟩
end Choice

/-! ### The neighbourhood -/

/-- The choices in the proof of Thm. `explicitslice`: `W° = {θ₁ ≠ 0, P ≠ 0}`. -/
structure Nbhd (D : ChartData k) where
  S : SliceData D
  θ' : FixedPoints.subalgebra k (ringB S.θ) SL(4, k)
  sq : EtaleSq (phi S) (phi_smul S) (evPt _ (p₀ S)) θ'
  P : invAlg k
  hP : ∃ n, θ' * jB S.θ ⟨S.θ, S.hinv⟩ ^ n = jB S.θ P

lemma exists_nbhd (D : ChartData k) {θ₀ : MvPolynomial (Fin 3 ⊕ Fin 3) k} (h : HInvariant θ₀)
    (h0 : eval 0 θ₀ ≠ 0) : ∃ N : Nbhd D, ∀ s, eval s N.S.θ ≠ 0 → eval s θ₀ ≠ 0 := by
  let S := SliceData.ofInv D h h0
  obtain ⟨θ', hθ'⟩ := etale_slice S
  obtain ⟨n, P, hP⟩ := BG_exists S.hinv θ'
  refine ⟨⟨S, θ', hθ'.sq, P, n, hP⟩, fun s hs h => hs ?_⟩
  change eval s (θ₀ * RI D ^ 8) = 0
  rw [map_mul, h, zero_mul]

namespace Nbhd
variable {D : ChartData k} (N : Nbhd D)

/-- `θ₁` as an element of `k[W]^H`. -/
noncomputable def th₁ : invAlg k := ⟨N.S.θ, N.S.hinv⟩

/-- `W° = {Θ ≠ 0}`. -/
noncomputable def Θ : invAlg k := N.th₁ * N.P

lemma ne₁ {s : Fin 3 ⊕ Fin 3 → k} (h : eval s N.Θ.1 ≠ 0) : eval s N.S.θ ≠ 0 := by
  have : eval s N.Θ.1 = eval s N.S.θ * eval s N.P.1 := map_mul _ _ _
  rw [this] at h; exact left_ne_zero_of_mul h

lemma ne₂ {s : Fin 3 ⊕ Fin 3 → k} (h : eval s N.Θ.1 ≠ 0) : eval s N.P.1 ≠ 0 := by
  have : eval s N.Θ.1 = eval s N.S.θ * eval s N.P.1 := map_mul _ _ _
  rw [this] at h; exact right_ne_zero_of_mul h

lemma θ'_pt (p : Yp N.S.θ) : N.θ'.1.1 p ≠ 0 ↔ eval p.1.2 N.P.1 ≠ 0 := by
  obtain ⟨n, h⟩ := N.hP
  have h1 : N.θ'.1.1 p * eval p.1.2 N.S.θ ^ n = eval p.1.2 N.P.1 := congrFun (congrArg (fun a => a.1.1) h) p
  rw [← h1, mul_ne_zero_iff, and_iff_left (pow_ne_zero n p.2.2)]

lemma Θ_zero : eval 0 N.Θ.1 ≠ 0 := by
  have : eval 0 N.Θ.1 = eval 0 N.S.θ * eval 0 N.P.1 := map_mul _ _ _
  rw [this]
  exact mul_ne_zero N.S.h0 ((N.θ'_pt (p₀ N.S)).mp N.sq.ne)

lemma I_ne {s : Fin 3 ⊕ Fin 3 → k} (h : eval s N.Θ.1 ≠ 0) : evalAt D.I (sliceAt s) ≠ 0 := by
  obtain ⟨R, hR⟩ := N.S.hdiv
  intro h0
  apply N.ne₁ h
  rw [hR, h0, zero_mul]

/-- Shrink the neighbourhood by an invariant. -/
noncomputable def shrink (Q : invAlg k) (hQ : eval 0 Q.1 ≠ 0) : Nbhd D where
  S := N.S
  θ' := N.θ' * jB N.S.θ Q
  sq := N.sq.mul (jB N.S.θ Q) hQ
  P := N.P * Q
  hP := by
    obtain ⟨n, h⟩ := N.hP
    exact ⟨n, by rw [mul_right_comm, h, map_mul]⟩

/-- `(B^G)_{θ'} = k[W]^H_Θ`. -/
lemma exists_eT : ∃ e : Localization.Away N.θ' ≃+* Localization.Away N.Θ,
    ∀ R : invAlg k, e (algebraMap _ _ (jB N.S.θ R)) = algebraMap _ _ R :=
  exists_loc_equiv (jB N.S.θ).toRingHom N.th₁ N.P (jB_isUnit N.S.hinv) (BG_exists N.S.hinv)
    (jB_eq N.S.hinv) N.θ' N.hP

noncomputable def eT : Localization.Away N.θ' ≃+* Localization.Away N.Θ := N.exists_eT.choose

lemma eT_apply (R : invAlg k) : N.eT (algebraMap _ _ (jB N.S.θ R)) = algebraMap _ _ R := N.exists_eT.choose_spec R

/-- Values of invariant functions. -/
lemma invEval_eT {s : Fin 3 ⊕ Fin 3 → k} (hs : eval s N.Θ.1 ≠ 0)
    (F : FixedPoints.subalgebra k (ringB N.S.θ) SL(4, k)) :
    invEval N.Θ s hs (N.eT (algebraMap _ _ F)) = F.1.1 (ptY s (N.ne₁ hs)) := by
  have hR : ∀ R : invAlg k, invEval N.Θ s hs (algebraMap _ _ R) = eval s R.1 := fun R =>
    IsLocalization.Away.lift_eq N.Θ _ R
  obtain ⟨n, Q, h⟩ := BG_exists N.S.hinv F
  have h1 : F.1.1 (ptY s (N.ne₁ hs)) * eval s N.S.θ ^ n = eval s Q.1 :=
    congrFun (congrArg (fun a => a.1.1) h) (ptY s (N.ne₁ hs))
  have h2 := congrArg (fun x => invEval N.Θ s hs (N.eT (algebraMap _ _ x))) h
  simp only [map_mul, map_pow, eT_apply, hR] at h2
  exact mul_right_cancel₀ (pow_ne_zero n (N.ne₁ hs)) (h2.trans h1.symm)

/-- The map `𝒪(D₊(I)) → k[W]^H_Θ`. -/
noncomputable def ψ : chartRing D.d D.I →+* Localization.Away N.Θ :=
  (N.eT.toRingHom.comp ((algebraMap _ (Localization.Away N.θ')).comp
    (invMap (phi N.S) (phi_smul N.S)).toRingHom)).comp (κ D)

lemma ψ_apply (x : chartRing D.d D.I) :
    N.ψ x = N.eT (algebraMap _ _ (invMap (phi N.S) (phi_smul N.S) (κ D x))) := rfl

lemma ψ_etale : IsEtaleHom (A := chartRing D.d D.I) (B := Localization.Away N.Θ) N.ψ :=
  RingHom.Etale.stableUnderComposition _ _ (.of_bijective (κ_bijective D))
    (RingHom.Etale.stableUnderComposition _ _ N.sq.etale (.of_bijective N.eT.bijective))

lemma xp_pt {s : Fin 3 ⊕ Fin 3 → k} (hs : eval s N.S.θ ≠ 0) : (N.S.xp (ptY s hs)).1 = sliceAt s := glAct_one _

lemma ψ_eval {s : Fin 3 ⊕ Fin 3 → k} (hs : eval s N.Θ.1 ≠ 0) :
    (invEval N.Θ s hs).comp N.ψ = chartEval D.d D.I (sliceAt s) (N.I_ne hs) := by
  ext x
  change invEval N.Θ s hs (N.ψ x) = _
  rw [ψ_apply, invEval_eT]
  change chartEval D.d D.I (N.S.xp (ptY s (N.ne₁ hs))).1 (N.S.xp _).2 x = _
  have : ∀ {f f' : CubicForm k} (h : evalAt D.I f ≠ 0) (h' : evalAt D.I f' ≠ 0), f = f' →
      chartEval D.d D.I f h x = chartEval D.d D.I f' h' x := by rintro f _ h h' rfl; rfl
  exact this _ _ (N.xp_pt _)

/-- Two points of `Y` over the same points of `X` and of `W°//H` are related. -/
lemma pt_unique {p p' : Yp N.S.θ} (hp : eval p.1.2 N.P.1 ≠ 0) {c : k} (hc : c ≠ 0)
    (h1 : glAct p.1.1 (sliceAt p.1.2) = c • glAct p'.1.1 (sliceAt p'.1.2))
    (h2 : ∀ Q : invAlg k, eval p.1.2 Q.1 = eval p'.1.2 Q.1) : ∀ b : ringB N.S.θ, b.1 p = b.1 p' := by
  have h := N.sq.pt_ext (evPt _ p) (evPt _ p') ((N.θ'_pt p).mpr hp)
    (fun a => D.ringA_scale a (N.S.xp p') (N.S.xp p) hc h1) (fun F => by
      obtain ⟨n, Q, hQ⟩ := BG_exists N.S.hinv F
      have e1 : F.1.1 p * eval p.1.2 N.S.θ ^ n = eval p.1.2 Q.1 := congrFun (congrArg (fun a => a.1.1) hQ) p
      have e2 : F.1.1 p' * eval p'.1.2 N.S.θ ^ n = eval p'.1.2 Q.1 := congrFun (congrArg (fun a => a.1.1) hQ) p'
      rw [← h2 Q, ← e1, ← show eval p.1.2 N.S.θ = eval p'.1.2 N.S.θ from h2 N.th₁] at e2
      exact (mul_right_cancel₀ (pow_ne_zero n p.2.2) e2).symm)
  exact fun b => DFunLike.congr_fun h b
end Nbhd

/-! ### Functions on `Y` separate its points -/

/-- The coefficients of `g · f₀`. -/
noncomputable def Gf {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k} (m : Mon3) : ringC θ :=
  (uForm (R := ringC θ) gE 0).coeff m.1

omit [CharZero k] [IsAlgClosed k] in
lemma Gf_apply {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k} (m : Mon3) (p : Yp θ) : (Gf m : ringC θ).1 p =
    coeffs (glAct p.1.1 f₀) m := by
  change evPt (ringC θ) p ((uForm (R := ringC θ) gE 0).coeff m.1) = _
  rw [← show sliceAt (0 : Fin 3 ⊕ Fin 3 → k) = f₀ from sliceForm_zero, coeffs, glAct_sliceAt,
    ← AlgHom.coe_toRingHom, ← MvPolynomial.coeff_map, map_uForm]
  congr 2

/-- `G_m⁷ L / det⁶` for a coefficient `L` of `g · f₀` or of `g · F_s`. -/
noncomputable def KB (θ : MvPolynomial (Fin 3 ⊕ Fin 3) k) (m : Mon3) (L : ringC θ)
    (hL : ∀ (p p' : Yp θ) (d : k), glAct p.1.1 f₀ = d ^ 3 • glAct p'.1.1 f₀ →
      glAct p.1.1 (sliceAt p.1.2) = d ^ 3 • glAct p'.1.1 (sliceAt p'.1.2) → L.1 p = d ^ 3 * L.1 p') : ringB θ :=
  ⟨fun p => (Gf m : ringC θ).1 p ^ 7 * L.1 p * (p.1.1.det)⁻¹ ^ 6,
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Gf m).2 7) L.2)
      (Subalgebra.pow_mem _ detInv_mem 6),
    fun p p' h => by
      obtain ⟨d, hd, h1, h2, h3⟩ := rel_f₀ h
      have e : (p.1.1.det)⁻¹ ^ 6 = (d ^ 24)⁻¹ * (p'.1.1.det)⁻¹ ^ 6 := by
        rw [inv_pow, inv_pow, show p.1.1.det ^ 6 = (p.1.1.det ^ 2) ^ 3 by ring, h1, ← mul_inv]; ring
      have hd' := pow_ne_zero 24 hd
      change (Gf m : ringC θ).1 p ^ 7 * L.1 p * (p.1.1.det)⁻¹ ^ 6 = (Gf m : ringC θ).1 p' ^ 7 * L.1 p' * (p'.1.1.det)⁻¹ ^ 6
      rw [Gf_apply, Gf_apply, h2, hL p p' d h2 h3, coeffs_smul, e]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp⟩

omit [IsAlgClosed k] in
lemma sliceAt_inj {s s' : Fin 3 ⊕ Fin 3 → k} (h : sliceAt s = sliceAt s') : s = s' := by
  have h1 : wF 0 s = wF 0 s' := by
    have := congrArg Subtype.val h
    rw [sliceAt_eq_wF, sliceAt_eq_wF] at this; exact add_left_cancel this
  have h2 : wF 0 (s - s') = 0 := by
    have e : wF 0 (s - s') = wF 0 s - wF 0 s' := by
      simp only [wF, Pi.sub_apply, map_sub, Fin.sum_univ_three, Pi.zero_apply, map_zero, zero_mul,
        Finset.sum_const_zero]
      ring
    rw [e, h1, sub_self]
  have := (lie_stab 0 (s - s') 0 (fun m => by rw [h2]; simp)).1
  exact sub_eq_zero.mp (funext this)

lemma glAct_mul_hMat (g : Matrix (Fin 4) (Fin 4) k) (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k)
    (ha : ∏ i, a i = 1) (s : Fin 3 ⊕ Fin 3 → k) :
    glAct (g * (d • hMat σ a)) (sliceAt s) = d ^ 3 • glAct g (sliceAt (sliceAct σ a s)) := by
  have h : glAct (hMat σ a) (sliceAt s) = sliceAt (sliceAct σ a s) := Subtype.ext (slice_equivariant σ a ha s)
  rw [glAct_mul, smul_glAct, glAct_smul, h]

/-- Points of `Y` with the same functions are in the same orbit of `𝐇`. -/
lemma rel_of_eq {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k} {p p' : Yp θ} (h : ∀ b : ringB θ, b.1 p = b.1 p') :
    Rel p.1 p'.1 := by
  have hf0 : glAct p.1.1 (f₀ : CubicForm k) ≠ 0 := fun h0 => f₀_ne_zero (k := k)
    (glAct_injective p.2.1 (h0.trans (Subtype.ext (map_zero _)).symm))
  obtain ⟨m, hm⟩ : ∃ m, coeffs (glAct p.1.1 f₀) m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf0 (coeffs_injective (funext fun m => by rw [hcon]; simp [coeffs]))
  set α := coeffs (glAct p.1.1 f₀) m ^ 7 * (p.1.1.det)⁻¹ ^ 6 with hα
  set β := coeffs (glAct p'.1.1 f₀) m ^ 7 * (p'.1.1.det)⁻¹ ^ 6 with hβ
  have hα0 : α ≠ 0 := mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ (inv_ne_zero p.2.1))
  have hG : ∀ j, α * coeffs (glAct p.1.1 f₀) j = β * coeffs (glAct p'.1.1 f₀) j := fun j => by
    have := h (KB θ m (Gf j) fun p p' d h2 _ => by
      rw [Gf_apply, Gf_apply, h2, coeffs_smul]; rfl)
    change (Gf m : ringC θ).1 p ^ 7 * (Gf j : ringC θ).1 p * _ = (Gf m : ringC θ).1 p' ^ 7 * (Gf j : ringC θ).1 p' * _ at this
    simp only [Gf_apply] at this
    rw [hα, hβ, mul_right_comm, this]; ring
  have hK : ∀ j, α * coeffs (glAct p.1.1 (sliceAt p.1.2)) j = β * coeffs (glAct p'.1.1 (sliceAt p'.1.2)) j := fun j => by
    have := h (KB θ m (Kf j) fun p p' d _ h3 => by
      rw [Kf_apply, Kf_apply, h3, coeffs_smul]; rfl)
    change (Gf m : ringC θ).1 p ^ 7 * (Kf j : ringC θ).1 p * _ = (Gf m : ringC θ).1 p' ^ 7 * (Kf j : ringC θ).1 p' * _ at this
    simp only [Gf_apply, Kf_apply] at this
    rw [hα, hβ, mul_right_comm, this]; ring
  have hβ0 : β ≠ 0 := fun h0 => mul_ne_zero hα0 hm (by rw [hG, h0, zero_mul])
  have toEq : ∀ {f f' : CubicForm k}, (∀ j, α * coeffs f j = β * coeffs f' j) → f = (α⁻¹ * β) • f' := by
    intro f f' H
    refine coeffs_injective (funext fun j => ?_)
    rw [coeffs_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← H, inv_mul_cancel_left₀ hα0]
  have h1 := toEq hG
  have h2 := toEq hK
  obtain ⟨d, σ, a, hd, ha, hg⟩ := rel_of_stab p.2.1 p'.2.1 (mul_ne_zero (inv_ne_zero hα0) hβ0) h1
  refine ⟨d, σ, a, hd, ha, hg, ?_⟩
  have e0 : glAct p.1.1 (f₀ : CubicForm k) = d ^ 3 • glAct p'.1.1 f₀ := by
    have := glAct_mul_hMat p'.1.1 d σ a ha 0
    rw [sliceAct_zero, sliceAt_zero] at this
    rw [hg, this]
  have e1 : glAct p.1.1 (sliceAt p.1.2) = d ^ 3 • glAct p'.1.1 (sliceAt (sliceAct σ a p.1.2)) := by
    rw [hg, glAct_mul_hMat _ _ _ _ ha]
  have hf0' : glAct p'.1.1 (f₀ : CubicForm k) ≠ 0 := fun h0 => hf0 (by rw [h1, h0, smul_zero])
  have hc : α⁻¹ * β = d ^ 3 := smul_left_injective k hf0' (h1.symm.trans e0)
  rw [hc] at h2
  exact sliceAt_inj (glAct_injective p'.2.1 (smul_right_injective _ (pow_ne_zero 3 hd) (h2.symm.trans e1)))

end CubicGIT
