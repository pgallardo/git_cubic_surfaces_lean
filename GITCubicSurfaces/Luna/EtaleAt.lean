import Mathlib
import TauCeti.RingTheory.Kaehler.FormallyEtale
import GITCubicSurfaces.Luna.Points

/-!
# A map of smooth varieties that is bijective on tangent vectors is étale

Blueprint M8.4, general part.
-/

set_option linter.style.haveILetI false

open Algebra TensorProduct

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

section Local
variable {T : Type u} [CommRing T] [IsLocalRing T] [Algebra T k]

/-- A nonzero finite module over a local ring has a nonzero functional to the residue field. -/
lemma exists_functional (hT : Function.Surjective (algebraMap T k)) (Q : Type u) [AddCommGroup Q]
    [Module T Q] [Module.Finite T Q] [Nontrivial Q] : ∃ ψ : Q →ₗ[T] k, ψ ≠ 0 := by
  obtain ⟨P, hP⟩ := IsCoatomic.exists_coatom (Submodule T Q)
  haveI : IsSimpleModule T (Q ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule T (Q ⧸ P)›
  have hk : I = RingHom.ker (algebraMap T k) := by
    rw [IsLocalRing.eq_maximalIdeal hI]
    exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hT)).symm
  let j : (T ⧸ I) →ₗ[T] k := I.liftQ (Algebra.linearMap T k) (by
    intro t ht; rw [hk] at ht; exact ht)
  refine ⟨j ∘ₗ e.toLinearMap ∘ₗ P.mkQ, fun h => ?_⟩
  obtain ⟨q, hq⟩ := P.mkQ_surjective (e.symm (Ideal.Quotient.mk I 1))
  have h1 := LinearMap.congr_fun h q
  simp only [LinearMap.comp_apply, hq, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.zero_apply] at h1
  have h2 : algebraMap T k 1 = 0 := h1
  rw [map_one] at h2; exact one_ne_zero h2

/-- A map of finite modules to a projective one that is bijective on functionals to the residue
field is bijective. -/
lemma bijective_of_functionals (hT : Function.Surjective (algebraMap T k)) {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [Module T M] [Module T N] [Module.Finite T M]
    [Module.Finite T N] [Module.Projective T N] (u : M →ₗ[T] N)
    (h1 : ∀ χ : N →ₗ[T] k, χ ∘ₗ u = 0 → χ = 0) (h2 : ∀ ψ : M →ₗ[T] k, ∃ χ : N →ₗ[T] k, χ ∘ₗ u = ψ) :
    Function.Bijective u := by
  have hs : Function.Surjective u := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    haveI : Nontrivial (N ⧸ LinearMap.range u) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨ψ, hψ⟩ := exists_functional hT (N ⧸ LinearMap.range u)
    apply hψ
    have := h1 (ψ ∘ₗ (LinearMap.range u).mkQ) (by
      ext m
      have : (LinearMap.range u).mkQ (u m) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨m, rfl⟩
      simp only [LinearMap.comp_apply, this, map_zero, LinearMap.zero_apply])
    ext q; exact LinearMap.congr_fun this q
  refine ⟨?_, hs⟩
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property u LinearMap.id hs
  have hs'' : ∀ n, u (s n) = n := fun n => LinearMap.congr_fun hs' n
  let r : M →ₗ[T] LinearMap.ker u := (LinearMap.id - s ∘ₗ u).codRestrict _ (fun m => by
    simp [LinearMap.mem_ker, hs''])
  have hr : ∀ m : LinearMap.ker u, r m = m := fun m => by
    apply Subtype.ext
    change (m : M) - s (u m) = m
    rw [LinearMap.mem_ker.mp m.2]; simp
  haveI : Module.Finite T (LinearMap.ker u) := .of_surjective r fun m => ⟨m, hr m⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  haveI : Nontrivial (LinearMap.ker u) := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨ψ, hψ⟩ := exists_functional hT (LinearMap.ker u)
  obtain ⟨χ, hχ⟩ := h2 (ψ ∘ₗ r)
  apply hψ
  ext m
  have := LinearMap.congr_fun hχ (m : M)
  simp only [LinearMap.comp_apply, hr, LinearMap.mem_ker.mp m.2, map_zero] at this
  simp [← this]
end Local

/-- **Étaleness from tangent vectors.** -/
theorem isEtaleAt_of_tangent {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.Smooth k A] [Algebra.Smooth k B] (φ : A →ₐ[k] B) (y : B →ₐ[k] k)
    (hinj : ∀ δ : B →ₗ[k] k, IsPtDer y δ → (∀ a, δ (φ a) = 0) → δ = 0)
    (hsurj : ∀ ε : A →ₗ[k] k, IsPtDer (y.comp φ) ε → ∃ δ : B →ₗ[k] k, IsPtDer y δ ∧
      ∀ a, δ (φ a) = ε a) :
    letI := φ.toRingHom.toAlgebra; haveI := RingHom.ker_isPrime y.toRingHom
      Algebra.IsEtaleAt A (RingHom.ker y.toRingHom) := by
  letI : Algebra A B := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun r => (φ.commutes r).symm
  haveI := RingHom.ker_isPrime y.toRingHom
  let T := Localization.AtPrime (RingHom.ker y.toRingHom)
  haveI : Algebra.FormallySmooth k T := by
    haveI : Algebra.FormallySmooth B T := .of_isLocalization (RingHom.ker y.toRingHom).primeCompl
    exact .comp k B T
  have hy : ∀ s : (RingHom.ker y.toRingHom).primeCompl, IsUnit (y.toRingHom s) := fun s =>
    isUnit_iff_ne_zero.mpr s.2
  let yT : T →+* k := IsLocalization.lift hy
  have hyT : ∀ b, yT (algebraMap B T b) = y b := fun b => IsLocalization.lift_eq _ _
  letI : Algebra T k := yT.toAlgebra
  have hsc : ∀ (t : T) (c : k), t • c = yT t * c := fun t c => rfl
  haveI : IsScalarTower k T k := .of_algebraMap_eq fun r => by
    change _ = yT (algebraMap k T r)
    rw [IsScalarTower.algebraMap_apply k B T, hyT, AlgHom.commutes]
  letI : Algebra A k := (y.comp φ).toRingHom.toAlgebra
  haveI : IsScalarTower A T k := .of_algebraMap_eq fun a => by
    change _ = yT (algebraMap A T a)
    rw [IsScalarTower.algebraMap_apply A B T, hyT]; rfl
  haveI : IsScalarTower k A k := .of_algebraMap_eq fun r => ((y.comp φ).commutes r).symm
  have hT : Function.Surjective (algebraMap T k) := fun c => ⟨algebraMap k T c, by
    rw [← IsScalarTower.algebraMap_apply k T k]; rfl⟩
  -- derivations of `T` with values in `k`
  have hder : ∀ D : Derivation k T k,
      IsPtDer y ((D : T →ₗ[k] k) ∘ₗ (IsScalarTower.toAlgHom k B T).toLinearMap) := by
    intro D a b
    change D (algebraMap B T (a * b)) = y a * D (algebraMap B T b) + y b * D (algebraMap B T a)
    rw [map_mul, D.leibniz, hsc, hsc, hyT, hyT]
  have hD0 : ∀ D : Derivation k T k, (∀ b, D (algebraMap B T b) = 0) → D = 0 := by
    intro D hD
    ext t
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker y.toRingHom).primeCompl t
    have h1 : D (IsLocalization.mk' T b s * algebraMap B T s) = 0 := by
      rw [IsLocalization.mk'_spec]; exact hD b
    rw [D.leibniz, hD, smul_zero, zero_add, hsc, hyT] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hy s).ne_zero
  have hext : ∀ δ : B →ₗ[k] k, IsPtDer y δ → ∃ D : Derivation k T k, ∀ b, D (algebraMap B T b) = δ b := by
    intro δ hδ
    have hu : ∀ s : (RingHom.ker y.toRingHom).primeCompl, IsUnit (hδ.toDual.toRingHom s) := fun s => by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]; exact (hδ.toDual_fst _).symm ▸ hy s
    let L : T →+* DualNumber k := IsLocalization.lift hu
    have hL : ∀ b, L (algebraMap B T b) = hδ.toDual b := fun b => IsLocalization.lift_eq _ _
    have hL1 : ∀ t, (L t).fst = yT t := by
      have : (TrivSqZeroExt.fstHom k k k).toRingHom.comp L = yT := by
        apply IsLocalization.ringHom_ext (RingHom.ker y.toRingHom).primeCompl
        ext b
        change (L (algebraMap B T b)).fst = yT (algebraMap B T b)
        rw [hL, hyT]; exact hδ.toDual_fst b
      exact fun t => RingHom.congr_fun this t
    have hLk : ∀ r : k, L (algebraMap k T r) = algebraMap k _ r := fun r => by
      rw [IsScalarTower.algebraMap_apply k B T, hL, AlgHom.commutes]
    refine ⟨Derivation.mk' { toFun := fun t => (L t).snd, map_add' := by simp, map_smul' := ?_ } ?_, ?_⟩
    · intro r t
      simp only [Algebra.smul_def, map_mul, hLk, RingHom.id_apply]
      simp [TrivSqZeroExt.algebraMap_eq_inl]
    · intro a b
      change (L (a * b)).snd = a • (L b).snd + b • (L a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hsc, hsc, ← hL1, ← hL1]; simp [mul_comm]
    · intro b
      change (L (algebraMap B T b)).snd = _
      rw [hL]; exact hδ.toDual_snd b
  haveI : Module.Finite T Ω[T⁄k] := by
    haveI : Algebra.EssFiniteType B T := .of_isLocalization _ (RingHom.ker y.toRingHom).primeCompl
    haveI : Algebra.EssFiniteType k T := .comp k B T
    infer_instance
  haveI : Module.Projective T Ω[T⁄k] := inferInstance
  haveI : Module.Finite T (T ⊗[A] Ω[A⁄k]) := inferInstance
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange k A T) := by
    refine bijective_of_functionals hT _ (fun χ hχ => ?_) (fun ψ => ?_)
    · have h0 : χ.compDer (KaehlerDifferential.D k T) = 0 := by
        apply hD0
        have := hinj _ (hder (χ.compDer (KaehlerDifferential.D k T))) (fun a => by
          have := LinearMap.congr_fun hχ (1 ⊗ₜ KaehlerDifferential.D k A a)
          simp only [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
            KaehlerDifferential.map_D, LinearMap.zero_apply] at this
          change χ (KaehlerDifferential.D k T (algebraMap B T (φ a))) = 0
          rw [← this, IsScalarTower.algebraMap_apply A B T]; rfl)
        exact fun b => LinearMap.congr_fun this b
      have h3 : (KaehlerDifferential.linearMapEquivDerivation k T) χ = 0 := h0
      exact (LinearEquiv.map_eq_zero_iff _).mp h3
    · -- the derivation of `A` given by `ψ`
      let ε : A →ₗ[k] k := { toFun := fun a => ψ (1 ⊗ₜ KaehlerDifferential.D k A a)
                             map_add' := by intro a b; rw [map_add, tmul_add, map_add]
                             map_smul' := by
                              intro r a
                              rw [Derivation.map_smul, RingHom.id_apply, ← LinearMap.map_smul_of_tower]
                              congr 1
                              rw [← algebraMap_smul A r (KaehlerDifferential.D k A a), tmul_smul,
                                algebraMap_smul] }
      have hε : IsPtDer (y.comp φ) ε := by
        intro a b
        have hs : ∀ (a : A) (ω : Ω[A⁄k]), ψ (1 ⊗ₜ (a • ω)) = (y.comp φ) a * ψ (1 ⊗ₜ ω) := by
          intro a ω
          rw [tmul_smul, ← algebraMap_smul T a, map_smul, hsc, IsScalarTower.algebraMap_apply A B T, hyT]
          rfl
        change ψ (1 ⊗ₜ KaehlerDifferential.D k A (a * b)) = _
        rw [Derivation.leibniz, tmul_add, map_add, hs, hs]; rfl
      obtain ⟨δ, hδ, hδε⟩ := hsurj ε hε
      obtain ⟨D, hD⟩ := hext δ hδ
      refine ⟨D.liftKaehlerDifferential, ?_⟩
      apply TensorProduct.AlgebraTensorModule.ext
      intro t ω
      have h1 : ∀ ω : Ω[A⁄k], D.liftKaehlerDifferential (KaehlerDifferential.map k k A T ω) = ψ (1 ⊗ₜ ω) := by
        intro ω
        have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        induction hω using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, rfl⟩ := hx
          rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D,
            IsScalarTower.algebraMap_apply A B T, hD]
          exact hδε a
        | zero => rw [map_zero, map_zero, tmul_zero, map_zero]
        | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, tmul_add, map_add]
        | smul a x _ hx =>
          rw [LinearMap.map_smul, ← algebraMap_smul T a, LinearMap.map_smul, hx, tmul_smul,
            ← algebraMap_smul T a (1 ⊗ₜ[A] x), LinearMap.map_smul]
      rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, LinearMap.map_smul, h1,
        ← LinearMap.map_smul, smul_tmul', smul_eq_mul, mul_one]
  exact TauCeti.formallyEtale_of_bijective_mapBaseChange hbij

end CubicGIT
