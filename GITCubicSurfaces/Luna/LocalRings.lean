import Mathlib
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Local rings along étale maps

Blueprint M8.9 and M8.10: descent of regularity and of the dimension, also modulo an ideal.
-/

set_option linter.style.haveILetI false

open IsLocalRing

namespace CubicGIT

universe u

section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]

/-- The local homomorphism of an étale algebra at a prime: flat, local, with field closed fibre. -/
lemma etale_local (P : Ideal B) [P.IsPrime] (p : Ideal A) [p.IsPrime] (h : p = P.comap (algebraMap A B)) :
    letI := (Localization.localRingHom p P (algebraMap A B) h).toAlgebra
    Module.Flat (Localization.AtPrime p) (Localization.AtPrime P) ∧
    IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) ∧
    (maximalIdeal (Localization.AtPrime p)).map (algebraMap _ (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) := by
  letI := (Localization.localRingHom p P (algebraMap A B) h).toAlgebra
  haveI : IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime P) := .of_algebraMap_eq fun a => by
    change _ = Localization.localRingHom p P (algebraMap A B) h (algebraMap _ _ a)
    rw [Localization.localRingHom_to_map]
    exact IsScalarTower.algebraMap_apply A B _ a
  have hl : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) :=
    Localization.isLocalHom_localRingHom p P (algebraMap A B) h
  haveI : Algebra.FormallyUnramified B (Localization.AtPrime P) := .of_isLocalization P.primeCompl
  haveI : Algebra.FormallyUnramified A (Localization.AtPrime P) := .comp A B _
  haveI : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime P) :=
    .of_restrictScalars A _ _
  haveI : Algebra.EssFiniteType B (Localization.AtPrime P) := .of_isLocalization _ P.primeCompl
  haveI : Algebra.EssFiniteType A (Localization.AtPrime P) := .comp A B _
  haveI : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime P) := .of_comp A _ _
  have hf : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  exact ⟨hf.localRingHom P p h, hl, Algebra.FormallyUnramified.map_maximalIdeal⟩
end

section
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [Module.Flat R S] [IsLocalHom (algebraMap R S)] [IsNoetherianRing S]

lemma descent (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    ringKrullDim S = ringKrullDim R ∧ (IsRegularLocalRing S → IsRegularLocalRing R) := by
  haveI : Algebra.HasGoingDown R S := .of_flat
  exact ⟨TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq h,
    fun _ => TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := S)⟩

/-- Descent modulo an ideal. -/
lemma descent_quotient (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (J : Ideal R)
    [IsRegularLocalRing (S ⧸ J.map (algebraMap R S))] : IsRegularLocalRing (R ⧸ J) ∧
      ringKrullDim (R ⧸ J) = ringKrullDim (S ⧸ J.map (algebraMap R S)) := by
  have hJS : J.map (algebraMap R S) ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have hJ : J ≠ ⊤ := by rintro rfl; exact hJS (Ideal.map_top _)
  haveI : IsLocalRing (R ⧸ J) := TauCeti.isLocalRing_quotient hJ
  have hs : ∀ (T : Type u) [CommRing T] [IsLocalRing T] (K : Ideal T) [IsLocalRing (T ⧸ K)],
      maximalIdeal (T ⧸ K) = (maximalIdeal T).map (Ideal.Quotient.mk K) := fun T _ _ K _ =>
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hcomp : (algebraMap (R ⧸ J) (S ⧸ J.map (algebraMap R S))).comp (Ideal.Quotient.mk J) =
      (Ideal.Quotient.mk _).comp (algebraMap R S) :=
    RingHom.ext Ideal.Quotient.algebraMap_quotient_map_quotient
  have h2 : (maximalIdeal (R ⧸ J)).map (algebraMap _ (S ⧸ J.map (algebraMap R S))) = maximalIdeal _ := by
    rw [hs R J, Ideal.map_map, hcomp, ← Ideal.map_map, h, ← hs S]
  haveI : IsLocalHom (algebraMap (R ⧸ J) (S ⧸ J.map (algebraMap R S))) :=
    ((IsLocalRing.local_hom_tfae _).out 1 3).mpr h2.le
  haveI : Module.Flat (R ⧸ J) (S ⧸ J.map (algebraMap R S)) := by
    exact Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S J).toLinearEquiv
  obtain ⟨h3, h4⟩ := descent h2
  exact ⟨h4 inferInstance, h3.symm⟩
end

end CubicGIT
