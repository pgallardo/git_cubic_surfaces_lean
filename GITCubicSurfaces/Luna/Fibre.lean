import GITCubicSurfaces.Luna.Onto

/-!
# The fibre square of Thm. `explicitslice` (b)

Blueprint M8.8. `N.Φ : 𝒪(π⁻¹(D₊(I))) → 𝒪(Γ ×^H W°)` is the map `F ↦ ((g, s) ↦ F(g · F_s))`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix CategoryTheory
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

section Ext
variable {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k}

omit [CharZero k] [IsAlgClosed k] in
lemma ringB_lift (hθ : HInvariant θ) {X : Type u} [CommRing X] (h : B1 k →+* X) (hu : IsUnit (h (θB hθ))) :
    ∃ m : ringB θ →+* X, ∀ b, m (ρB θ b) = h b := by
  letI := (ρB θ).toRingHom.toAlgebra
  haveI := isLocalization_ρB hθ
  exact ⟨IsLocalization.Away.lift (θB hθ) hu, fun b => IsLocalization.Away.lift_eq (S := ringB θ) (θB hθ) hu b⟩

omit [CharZero k] [IsAlgClosed k] in
lemma ringB_hom_ext (hθ : HInvariant θ) {X : Type u} [CommRing X] {m m' : ringB θ →+* X}
    (h : ∀ b, m (ρB θ b) = m' (ρB θ b)) : m = m' := by
  letI := (ρB θ).toRingHom.toAlgebra
  haveI := isLocalization_ρB hθ
  exact IsLocalization.ringHom_ext (.powers (θB hθ)) (RingHom.ext h)
end Ext

namespace Nbhd
variable {D : ChartData k} (N : Nbhd D)

/-- The slice data given by `W°`. -/
noncomputable def S₂ : SliceData D where
  θ := N.Θ.1
  hinv := N.Θ.2
  h0 := N.Θ_zero
  hdiv := by
    obtain ⟨R, hR⟩ := N.S.hdiv
    exact ⟨R * N.P.1, fun s => by
      have : eval s N.Θ.1 = eval s N.S.θ * eval s N.P.1 := map_mul _ _ _
      rw [this, hR, map_mul, mul_assoc]⟩

/-- `𝒪(π⁻¹(D₊(I))) → 𝒪(Γ ×^H W°)`. -/
noncomputable def Φ : D.ringA →ₐ[k] ringB N.Θ.1 := phi N.S₂

/-- `k[W]^H_Θ → 𝒪(Γ ×^H W°)`. -/
noncomputable def jΘ : Localization.Away N.Θ →+* ringB N.Θ.1 :=
  IsLocalization.Away.lift N.Θ
    (g := (FixedPoints.subalgebra k (ringB N.Θ.1) SL(4, k)).val.toRingHom.comp (jB N.Θ.1).toRingHom)
    ((jB_isUnit N.Θ.2).map (FixedPoints.subalgebra k (ringB N.Θ.1) SL(4, k)).val)

lemma jΘ_apply (R : invAlg k) (p : Yp N.Θ.1) : (N.jΘ (algebraMap _ _ R)).1 p = eval p.1.2 R.1 :=
  congrFun (congrArg Subtype.val (IsLocalization.Away.lift_eq N.Θ _ R)) p

/-- `W° ⊆ W₁`. -/
def ιΘ (p : Yp N.Θ.1) : Yp N.S.θ := ⟨p.1, p.2.1, N.ne₁ p.2.2⟩

lemma ιΘ_mem {F : Yp N.S.θ → k} (hF : F ∈ ringC N.S.θ) : (fun p => F (N.ιΘ p)) ∈ ringC N.Θ.1 := by
  refine ringC_comp (ringC N.Θ.1) N.ιΘ (fun i j => entry_mem i j) (fun i => coord_mem i) detInv_mem ?_ hF
  have := Subalgebra.mul_mem _ (wpoly_mem (θ := N.Θ.1) N.P.1) thetaInv_mem
  convert this using 1
  funext p
  have e : eval p.1.2 N.Θ.1 = eval p.1.2 N.S.θ * eval p.1.2 N.P.1 := map_mul _ _ _
  change (eval p.1.2 N.S.θ)⁻¹ = eval p.1.2 N.P.1 * (eval p.1.2 N.Θ.1)⁻¹
  rw [e, mul_inv, mul_comm (eval p.1.2 N.S.θ)⁻¹, mul_inv_cancel_left₀ (N.ne₂ p.2.2)]

/-- Restriction of functions. -/
noncomputable def res : ringB N.S.θ →+* ringB N.Θ.1 where
  toFun F := ⟨fun p => F.1 (N.ιΘ p), N.ιΘ_mem F.2.1, fun _ _ h => F.2.2 _ _ h⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma res_phi (F : D.ringA) : N.res (phi N.S F) = N.Φ F := rfl
lemma res_ρB (b : B1 k) : N.res (ρB _ b) = ρB _ b := rfl
lemma res_jB (R : invAlg k) : N.res (jB N.S.θ R).1 = N.jΘ (algebraMap _ _ R) :=
  Subtype.ext (_root_.funext fun p => (N.jΘ_apply R p).symm)

lemma res_BG (F : FixedPoints.subalgebra k (ringB N.S.θ) SL(4, k)) : N.res F.1 = N.jΘ (N.eT (algebraMap _ _ F)) := by
  obtain ⟨n, Q, h⟩ := BG_exists N.S.hinv F
  have h1 : N.res F.1 * N.res (jB N.S.θ N.th₁).1 ^ n = N.res (jB N.S.θ Q).1 := by
    rw [← h]; rfl
  have h2 := congrArg (fun x => N.jΘ (N.eT (algebraMap _ _ x))) h
  simp only [map_mul, map_pow, eT_apply] at h2
  rw [res_jB, res_jB, ← h2] at h1
  have hu : IsUnit (N.jΘ (algebraMap _ _ N.th₁) ^ n) := by
    rw [← res_jB]
    exact (((jB_isUnit N.S.hinv).map (FixedPoints.subalgebra k (ringB N.S.θ) SL(4, k)).val).map N.res).pow n
  exact hu.mul_right_cancel h1

/-- The square commutes. -/
lemma comm_sq (x : chartRing D.d D.I) : N.Φ (κ D x).1 = N.jΘ (N.ψ x) := by
  rw [ψ_apply, ← res_BG, ← res_phi]; rfl

lemma th_unit {X : Type u} [CommRing X] (g : Localization.Away N.Θ →+* X) : IsUnit (g (algebraMap _ _ N.Θ)) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away N.Θ) N.Θ).map g

/-- **Thm. `explicitslice` (b)**: the square is a fibre square. -/
theorem isPushout : IsPushout
    (CommRingCat.ofHom ((FixedPoints.subalgebra k D.ringA SL(4, k)).val.toRingHom.comp (κ D)))
    (CommRingCat.ofHom (R := chartRing D.d D.I) (S := Localization.Away N.Θ) N.ψ)
    (CommRingCat.ofHom N.Φ.toRingHom)
    (CommRingCat.ofHom (R := Localization.Away N.Θ) (S := ringB N.Θ.1) N.jΘ) := by
  have hdesc : ∀ {X : Type u} [CommRing X] (f : D.ringA →+* X) (g : Localization.Away N.Θ →+* X),
      (∀ x, f (κ D x).1 = g (N.ψ x)) → ∃ m : ringB N.Θ.1 →+* X, (∀ a, m (N.Φ a) = f a) ∧ ∀ t, m (N.jΘ t) = g t := by
    intro X _ f g h
    let w : FixedPoints.subalgebra k (ringB N.S.θ) SL(4, k) →+* X := (g.comp N.eT.toRingHom).comp (algebraMap _ _)
    have hw : ∀ F, w F = g (N.eT (algebraMap _ _ F)) := fun _ => rfl
    obtain ⟨m₁, h1, h2⟩ := N.sq.desc f w (by
      rw [hw]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away N.θ') N.θ').map N.eT).map g)
      (fun a => by obtain ⟨x, rfl⟩ := (κ_bijective D).2 a; exact h x)
    have h3 : m₁ (ρB _ (θB N.Θ.2)) = g (algebraMap _ _ N.Θ) := by
      have := h2 (jB N.S.θ N.Θ)
      rw [hw, eT_apply] at this; exact this
    obtain ⟨m, hm⟩ := ringB_lift N.Θ.2 (m₁.comp (ρB _).toRingHom) (by
      change IsUnit (m₁ (ρB _ (θB N.Θ.2)))
      rw [h3]; exact N.th_unit g)
    have h4 : m.comp N.res = m₁ := ringB_hom_ext N.S.hinv fun b => (congrArg m (N.res_ρB b)).trans (hm b)
    refine ⟨m, fun a => ?_, ?_⟩
    · rw [← res_phi]; exact (DFunLike.congr_fun h4 _).trans (h1 a)
    · have : m.comp N.jΘ = g := IsLocalization.ringHom_ext (.powers N.Θ) (RingHom.ext fun R => by
        change m (N.jΘ (algebraMap _ _ R)) = g (algebraMap _ _ R)
        rw [← res_jB, ← eT_apply, ← hw, ← h2]; exact DFunLike.congr_fun h4 _)
      exact fun t => DFunLike.congr_fun this t
  have hext : ∀ {X : Type u} [CommRing X] (m m' : ringB N.Θ.1 →+* X), (∀ a, m (N.Φ a) = m' (N.Φ a)) →
      (∀ t, m (N.jΘ t) = m' (N.jΘ t)) → m = m' := by
    intro X _ m m' h1 h2
    have h3 : m.comp N.res = m'.comp N.res := N.sq.hom_ext _ _ (by
      change IsUnit (m (N.res N.θ'.1))
      rw [res_BG]
      exact (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away N.θ') N.θ').map N.eT).map N.jΘ).map m)
      (fun a => h1 a) (fun b => by
        change m (N.res b.1) = m' (N.res b.1)
        rw [res_BG]; exact h2 _)
    exact ringB_hom_ext N.Θ.2 fun b => DFunLike.congr_fun h3 (ρB _ b)
  refine ⟨⟨?_⟩, ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_)⟩⟩
  · exact CommRingCat.hom_ext (RingHom.ext fun x => N.comm_sq x)
  · exact CommRingCat.ofHom (hdesc s.inl.hom s.inr.hom (fun x =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x)).choose
  · ext a
    exact (hdesc s.inl.hom s.inr.hom (fun x =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x)).choose_spec.1 a
  · ext a
    exact (hdesc s.inl.hom s.inr.hom (fun x =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x)).choose_spec.2 a
  · have hs := (hdesc s.inl.hom s.inr.hom (fun x =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x)).choose_spec
    apply CommRingCat.hom_ext
    exact hext _ _ (fun a => (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) a).trans (hs.1 a).symm)
      (fun a => (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h2) a).trans (hs.2 a).symm)
end Nbhd

end CubicGIT
