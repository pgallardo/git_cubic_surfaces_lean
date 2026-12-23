import GITCubicSurfaces.Luna.Hyps

/-!
# Consequences of the fibre square in Luna's lemma

Blueprint M8.6. The square is used through its universal property (`EtaleSliceAt.desc`,
`EtaleSliceAt.hom_ext`), which does not depend on the models of the localizations.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix CategoryTheory
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- Étaleness survives a further localization. -/
lemma etale_away_mul {R R' : Type u} [CommRing R] [CommRing R'] (f : R' →+* R) (θ b : R)
    (hf : ((algebraMap R (Localization.Away θ)).comp f).Etale) :
    ((algebraMap R (Localization.Away (θ * b))).comp f).Etale := by
  let T := Localization.Away (algebraMap R (Localization.Away θ) b)
  haveI : IsLocalization.Away (θ * b) T := IsLocalization.Away.mul' (Localization.Away θ) T θ b
  let e : T ≃ₐ[R] Localization.Away (θ * b) := IsLocalization.algEquiv (.powers (θ * b)) _ _
  have h1 : (algebraMap (Localization.Away θ) T).Etale := by
    rw [RingHom.etale_algebraMap]
    exact Algebra.Etale.of_isLocalizationAway (algebraMap R (Localization.Away θ) b)
  have h2 : e.toRingEquiv.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  have h3 := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ hf h1) h2
  convert h3 using 1
  ext a
  change _ = e (algebraMap (Localization.Away θ) T (algebraMap R _ (f a)))
  rw [← IsScalarTower.algebraMap_apply, e.commutes]; rfl

section Square
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [MulSemiringAction SL(4, k) A] [MulSemiringAction SL(4, k) B]
    [SMulCommClass SL(4, k) k A] [SMulCommClass SL(4, k) k B]
    {φ : A →ₐ[k] B} {hφ : ∀ (g : SL(4, k)) (a : A), φ (g • a) = g • φ a} {y : B →ₐ[k] k}
    {θ : FixedPoints.subalgebra k B SL(4, k)}

lemma awayMap_eq (b : FixedPoints.subalgebra k B SL(4, k)) :
    Localization.awayMap (FixedPoints.subalgebra k B SL(4, k)).val.toRingHom θ (algebraMap _ _ b) =
      algebraMap _ _ b.1 := IsLocalization.map_eq _ b

/-- What is used of `EtaleSliceAt`; it does not mention a model of the localizations of `B`. -/
structure EtaleSq (φ : A →ₐ[k] B) (hφ : ∀ (g : SL(4, k)) (a : A), φ (g • a) = g • φ a) (y : B →ₐ[k] k)
    (θ : FixedPoints.subalgebra k B SL(4, k)) : Prop where
  ne : y θ.1 ≠ 0
  etale : ((algebraMap _ (Localization.Away θ)).comp (invMap φ hφ).toRingHom).Etale
  desc : ∀ {X : Type u} [CommRing X] (x : A →+* X) (w : FixedPoints.subalgebra k B SL(4, k) →+* X),
    IsUnit (w θ) → (∀ a : FixedPoints.subalgebra k A SL(4, k), x a.1 = w (invMap φ hφ a)) →
    ∃ z : B →+* X, (∀ a, z (φ a) = x a) ∧ ∀ b : FixedPoints.subalgebra k B SL(4, k), z b.1 = w b
  hom_ext : ∀ {X : Type u} [CommRing X] (z z' : B →+* X), IsUnit (z θ.1) → (∀ a, z (φ a) = z' (φ a)) →
    (∀ b : FixedPoints.subalgebra k B SL(4, k), z b.1 = z' b.1) → z = z'

/-- Maps out of `B`: existence. -/
lemma EtaleSliceAt.desc (h : EtaleSliceAt φ hφ y θ) {X : Type u} [CommRing X] (x : A →+* X)
    (w : FixedPoints.subalgebra k B SL(4, k) →+* X) (hw : IsUnit (w θ))
    (hxw : ∀ a : FixedPoints.subalgebra k A SL(4, k), x a.1 = w (invMap φ hφ a)) :
    ∃ z : B →+* X, (∀ a, z (φ a) = x a) ∧ ∀ b : FixedPoints.subalgebra k B SL(4, k), z b.1 = w b := by
  obtain ⟨-, -, hp⟩ := h
  let w' : Localization.Away θ →+* X := IsLocalization.Away.lift θ (g := w) hw
  have hw' : ∀ b, w' (algebraMap _ _ b) = w b := fun b => IsLocalization.Away.lift_eq θ _ b
  have comm : CommRingCat.ofHom (FixedPoints.subalgebra k A SL(4, k)).val.toRingHom ≫ CommRingCat.ofHom x =
      CommRingCat.ofHom ((algebraMap _ (Localization.Away θ)).comp (invMap φ hφ).toRingHom) ≫
        CommRingCat.ofHom w' := by
    ext a
    exact (hxw a).trans (hw' _).symm
  let zz := hp.desc (CommRingCat.ofHom x) (CommRingCat.ofHom w') comm
  refine ⟨zz.hom.comp (algebraMap B _), fun a => ?_, fun b => ?_⟩
  · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (hp.inl_desc (CommRingCat.ofHom x) (CommRingCat.ofHom w') comm)) a
  · have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (hp.inr_desc (CommRingCat.ofHom x) (CommRingCat.ofHom w') comm)) (algebraMap _ _ b)
    refine Eq.trans ?_ (h3.trans (hw' b))
    change zz.hom _ = zz.hom (Localization.awayMap _ θ (algebraMap _ _ b))
    rw [awayMap_eq]

/-- Maps out of `B`: uniqueness. -/
lemma EtaleSliceAt.hom_ext (h : EtaleSliceAt φ hφ y θ) {X : Type u} [CommRing X] (z z' : B →+* X)
    (hz : IsUnit (z θ.1)) (h1 : ∀ a, z (φ a) = z' (φ a))
    (h2 : ∀ b : FixedPoints.subalgebra k B SL(4, k), z b.1 = z' b.1) : z = z' := by
  obtain ⟨-, -, hp⟩ := h
  have hz' : IsUnit (z' θ.1) := by rwa [← h2]
  let t := (FixedPoints.subalgebra k B SL(4, k)).val.toRingHom θ
  let l : Localization.Away t →+* X := IsLocalization.Away.lift t (g := z) hz
  let l' : Localization.Away t →+* X := IsLocalization.Away.lift t (g := z') hz'
  have hl : ∀ b, l (algebraMap _ _ b) = z b := fun b => IsLocalization.Away.lift_eq t _ b
  have hl' : ∀ b, l' (algebraMap _ _ b) = z' b := fun b => IsLocalization.Away.lift_eq t _ b
  have key : CommRingCat.ofHom l = CommRingCat.ofHom l' := by
    apply hp.hom_ext
    · ext a
      exact (hl _).trans ((h1 a).trans (hl' _).symm)
    · apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (.powers θ)
      ext b
      change l (Localization.awayMap _ θ (algebraMap _ _ b)) = l' (Localization.awayMap _ θ (algebraMap _ _ b))
      rw [awayMap_eq]
      exact (hl _).trans ((h2 b).trans (hl' _).symm)
  ext b
  rw [← hl, ← hl']
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) (algebraMap _ _ b)

lemma EtaleSliceAt.sq (h : EtaleSliceAt φ hφ y θ) : EtaleSq φ hφ y θ :=
  ⟨h.1, h.2.1, h.desc, h.hom_ext⟩

/-- `θ` may be multiplied by an invariant. -/
lemma EtaleSq.mul (h : EtaleSq φ hφ y θ) (b : FixedPoints.subalgebra k B SL(4, k)) (hb : y b.1 ≠ 0) :
    EtaleSq φ hφ y (θ * b) where
  ne := by
    change y (θ.1 * b.1) ≠ 0
    rw [map_mul]; exact mul_ne_zero h.ne hb
  etale := etale_away_mul _ θ b h.etale
  desc x w hw := h.desc x w (isUnit_of_mul_isUnit_left (y := w b) (by rw [← map_mul]; exact hw))
  hom_ext z z' hz := h.hom_ext z z' (isUnit_of_mul_isUnit_left (y := z b.1) (by
    rw [← map_mul]; exact hz))

/-- Points of `X` and of `Y // G` with the same image come from a point of `Y`. -/
lemma EtaleSq.exists_pt (h : EtaleSq φ hφ y θ) (x : A →ₐ[k] k)
    (w : FixedPoints.subalgebra k B SL(4, k) →ₐ[k] k) (hw : w θ ≠ 0)
    (hxw : ∀ a : FixedPoints.subalgebra k A SL(4, k), x a.1 = w (invMap φ hφ a)) :
    ∃ z : B →ₐ[k] k, (∀ a, z (φ a) = x a) ∧ ∀ b : FixedPoints.subalgebra k B SL(4, k), z b.1 = w b := by
  obtain ⟨z₀, h1, h2⟩ := h.desc x.toRingHom w.toRingHom (isUnit_iff_ne_zero.mpr hw) hxw
  refine ⟨{ z₀ with commutes' := fun r => ?_ }, h1, h2⟩
  have h4 := h1 (algebraMap k A r)
  rw [φ.commutes] at h4
  exact h4.trans (x.commutes r)

/-- A point of `Y` is determined by its images in `X` and in `Y // G`. -/
lemma EtaleSq.pt_ext (h : EtaleSq φ hφ y θ) (z z' : B →ₐ[k] k) (hz : z θ.1 ≠ 0)
    (h1 : ∀ a, z (φ a) = z' (φ a)) (h2 : ∀ b : FixedPoints.subalgebra k B SL(4, k), z b.1 = z' b.1) :
    z = z' :=
  AlgHom.ext fun b => DFunLike.congr_fun
    (h.hom_ext z.toRingHom z'.toRingHom (isUnit_iff_ne_zero.mpr hz) h1 h2) b
end Square

end CubicGIT
