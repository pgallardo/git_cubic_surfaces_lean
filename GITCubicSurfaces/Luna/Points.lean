import Mathlib

/-!
# Points of finitely generated algebras, generic smoothness and derivations at points

Blueprint M8, general commutative algebra. `k` is algebraically closed; a point of a `k`-algebra `S`
is an algebra map `S →ₐ[k] k`.
-/

set_option linter.style.haveILetI false

open Algebra

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- A maximal ideal of a finitely generated algebra is a point. -/
lemma exists_point_of_isMaximal [IsAlgClosed k] {S : Type u} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (m : Ideal S) [hm : m.IsMaximal] :
    ∃ x : S →ₐ[k] k, RingHom.ker x.toRingHom = m := by
  letI := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (S ⧸ m) := .of_surjective (Ideal.Quotient.mkₐ k m)
    (Ideal.Quotient.mkₐ_surjective k m)
  haveI : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  have hb : Function.Bijective (algebraMap k (S ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] (S ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId k _) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext s
  rw [RingHom.mem_ker]
  change e.symm (Ideal.Quotient.mk m s) = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- A nonzero finitely generated algebra has a point. -/
lemma exists_point [IsAlgClosed k] (S : Type u) [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] [Nontrivial S] : Nonempty (S →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  obtain ⟨x, -⟩ := exists_point_of_isMaximal (k := k) m
  exact ⟨x⟩

/-- An element that is not nilpotent is nonzero at some point. -/
lemma exists_point_ne_zero [IsAlgClosed k] {S : Type u} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] {f : S} (hf : ¬ IsNilpotent f) : ∃ x : S →ₐ[k] k, x f ≠ 0 := by
  haveI : Nontrivial (Localization.Away f) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : (0 : S) ∈ Submonoid.powers f :=
      (IsLocalization.subsingleton_iff (S := Localization.Away f) (M := .powers f)).mp h
    obtain ⟨n, hn⟩ := this
    exact hf ⟨n, hn⟩
  haveI : Algebra.FiniteType S (Localization.Away f) :=
    IsLocalization.finiteType_of_monoid_fg (.powers f) _
  haveI : Algebra.FiniteType k (Localization.Away f) := .trans ‹_› this
  obtain ⟨y⟩ := exists_point (k := k) (Localization.Away f)
  refine ⟨y.comp (IsScalarTower.toAlgHom k S _), fun h => ?_⟩
  have hu : IsUnit (algebraMap S (Localization.Away f) f) :=
    IsLocalization.Away.algebraMap_isUnit f
  exact (hu.map y).ne_zero h

instance ker_point_isPrime {S : Type u} [CommRing S] [Algebra k S] (x : S →ₐ[k] k) :
    (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _

/-! ### Smoothness -/

/-- An algebra that is smooth at all points is smooth. -/
lemma smooth_of_points [IsAlgClosed k] {S : Type u} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (h : ∀ x : S →ₐ[k] k, IsSmoothAt k (RingHom.ker x.toRingHom)) :
    Algebra.Smooth k S := by
  haveI : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  suffices h : Algebra.FormallySmooth k S from ⟨h, inferInstance⟩
  rw [← smoothLocus_eq_univ_iff]
  by_contra hne
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.2.ne_top
  obtain ⟨x, hx⟩ := exists_point_of_isMaximal (k := k) m
  have h1 : (⟨m, hm.isPrime⟩ : PrimeSpectrum S) ∈ smoothLocus k S := by
    subst hx; exact h x
  have h2 : p ⤳ (⟨m, hm.isPrime⟩ : PrimeSpectrum S) :=
    (PrimeSpectrum.le_iff_specializes _ _).mp hpm
  exact hp (h2.mem_open isOpen_smoothLocus h1)

/-- Smoothness at a point is preserved by automorphisms. -/
lemma isSmoothAt_of_algEquiv {S : Type u} [CommRing S] [Algebra k S] (e : S ≃ₐ[k] S)
    (x : S →ₐ[k] k) (h : IsSmoothAt k (RingHom.ker (x.comp e.toAlgHom).toRingHom)) :
    IsSmoothAt k (RingHom.ker x.toRingHom) := by
  have H : (RingHom.ker (x.comp e.toAlgHom).toRingHom).primeCompl.map e =
      (RingHom.ker x.toRingHom).primeCompl := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      change x (e (e.symm s)) ≠ 0
      rw [e.apply_symm_apply]; exact hs
  exact Algebra.FormallySmooth.of_equiv (IsLocalization.algEquivOfAlgEquiv
    (Localization.AtPrime (RingHom.ker (x.comp e.toAlgHom).toRingHom))
    (Localization.AtPrime (RingHom.ker x.toRingHom)) e H)

/-- Generic smoothness. -/
lemma exists_smooth_locus [CharZero k] {S : Type u} [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.FiniteType k S] :
    ∃ f : S, f ≠ 0 ∧ ∀ x : S →ₐ[k] k, x f ≠ 0 → IsSmoothAt k (RingHom.ker x.toRingHom) := by
  haveI : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  let F := Localization.AtPrime (⊥ : Ideal S)
  haveI : IsFractionRing S F := by
    change IsLocalization (nonZeroDivisors S) F
    rw [← Ideal.primeCompl_bot]; infer_instance
  letI : Field F := IsFractionRing.toField S
  haveI : Algebra.EssFiniteType S F := .of_isLocalization _ (⊥ : Ideal S).primeCompl
  haveI : Algebra.EssFiniteType k F := .comp k S F
  haveI : IsSmoothAt k (⊥ : Ideal S) := Algebra.FormallySmooth.of_perfectField
  obtain ⟨f, hf, hs⟩ := IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal S)
  refine ⟨f, by simpa using hf, fun x hx => ?_⟩
  have h1 : ↑(PrimeSpectrum.basicOpen f) ⊆ smoothLocus k S :=
    basicOpen_subset_smoothLocus_iff.mpr hs.formallySmooth
  exact h1 (show (⟨RingHom.ker x.toRingHom, inferInstance⟩ : PrimeSpectrum S) ∈
    PrimeSpectrum.basicOpen f from hx)

/-! ### Derivations at points -/

/-- `D` is a derivation at the point `x`: a tangent vector. -/
def IsPtDer {S : Type u} [CommRing S] [Algebra k S] (x : S →ₐ[k] k) (D : S →ₗ[k] k) : Prop :=
  ∀ a b, D (a * b) = x a * D b + x b * D a

lemma IsPtDer.one {S : Type u} [CommRing S] [Algebra k S] {x : S →ₐ[k] k} {D : S →ₗ[k] k}
    (h : IsPtDer x D) : D 1 = 0 := by
  have := h 1 1
  simp only [mul_one, map_one, one_mul] at this
  exact left_eq_add.mp this

/-- The map to the dual numbers given by a tangent vector. -/
def IsPtDer.toDual {S : Type u} [CommRing S] [Algebra k S] {x : S →ₐ[k] k} {D : S →ₗ[k] k}
    (h : IsPtDer x D) : S →ₐ[k] DualNumber k where
  toFun a := TrivSqZeroExt.inl (x a) + TrivSqZeroExt.inr (D a)
  map_one' := by ext <;> simp [h.one]
  map_zero' := by ext <;> simp
  map_mul' a b := by ext <;> simp [h a b, mul_comm]
  map_add' a b := by ext <;> simp
  commutes' c := by
    have : D (algebraMap k S c) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h.one, smul_zero]
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, this]

lemma IsPtDer.toDual_fst {S : Type u} [CommRing S] [Algebra k S] {x : S →ₐ[k] k} {D : S →ₗ[k] k}
    (h : IsPtDer x D) (a : S) : (h.toDual a).fst = x a := by
  change (TrivSqZeroExt.inl (x a) + TrivSqZeroExt.inr (D a)).fst = _; simp

lemma IsPtDer.toDual_snd {S : Type u} [CommRing S] [Algebra k S] {x : S →ₐ[k] k} {D : S →ₗ[k] k}
    (h : IsPtDer x D) (a : S) : (h.toDual a).snd = D a := by
  change (TrivSqZeroExt.inl (x a) + TrivSqZeroExt.inr (D a)).snd = _; simp

lemma isPtDer_of_dual {S : Type u} [CommRing S] [Algebra k S] (Φ : S →ₐ[k] DualNumber k) :
    IsPtDer ((TrivSqZeroExt.fstHom k k k).comp Φ)
      ((TrivSqZeroExt.sndHom k k).restrictScalars k ∘ₗ Φ.toLinearMap) := by
  intro a b
  change (Φ (a * b)).snd = (Φ a).fst * (Φ b).snd + (Φ b).fst * (Φ a).snd
  rw [map_mul, TrivSqZeroExt.snd_mul]; simp [mul_comm]

/-- The ideal `(ε)` is nilpotent. -/
lemma nilp (I : Ideal (DualNumber k)) (h : ∀ a ∈ I, a.fst = 0) : IsNilpotent I := by
  have h1 : I * I = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    have ha' := h a ha
    have hb' := h b hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha', hb']
  refine ⟨2, ?_⟩
  first
  | (rw [Submodule.pow_succ, Submodule.pow_one]; exact h1)
  | (erw [pow_two]; exact h1)
  | (simp only [pow_succ, pow_zero, one_mul]; exact h1)

/-- Generically, tangent vectors lift along a dominant map. -/
lemma exists_lift_locus [CharZero k] {B C : Type u} [CommRing B] [CommRing C] [IsDomain B]
    [IsDomain C] [Algebra k B] [Algebra k C] [Algebra.FiniteType k B] [Algebra.FiniteType k C]
    (i : B →ₐ[k] C) (hi : Function.Injective i) :
    ∃ f : C, f ≠ 0 ∧ ∀ c : C →ₐ[k] k, c f ≠ 0 → ∀ δ : B →ₗ[k] k, IsPtDer (c.comp i) δ →
      ∃ D : C →ₗ[k] k, IsPtDer c D ∧ ∀ b, D (i b) = δ b := by
  letI : Algebra B C := i.toRingHom.toAlgebra
  haveI : IsScalarTower k B C := .of_algebraMap_eq fun r => (i.commutes r).symm
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : Algebra.FiniteType B C := .of_restrictScalars_finiteType k B C
  haveI : Algebra.FinitePresentation B C := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  haveI : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).mpr hi
  let F := Localization.AtPrime (⊥ : Ideal C)
  haveI : IsFractionRing C F := by
    change IsLocalization (nonZeroDivisors C) F
    rw [← Ideal.primeCompl_bot]; infer_instance
  letI : Field F := IsFractionRing.toField C
  haveI : FaithfulSMul B F := (faithfulSMul_iff_algebraMap_injective B F).mpr (by
    rw [IsScalarTower.algebraMap_eq B C F]
    exact (IsFractionRing.injective C F).comp hi)
  let E := FractionRing B
  letI : Algebra E F := FractionRing.liftAlgebra B F
  haveI : IsScalarTower B E F := FractionRing.isScalarTower_liftAlgebra B F
  haveI : CharZero E := charZero_of_injective_algebraMap (R := k) (A := E) (algebraMap k E).injective
  haveI : Algebra.EssFiniteType C F := .of_isLocalization _ (⊥ : Ideal C).primeCompl
  haveI : Algebra.EssFiniteType B F := .comp B C F
  haveI : Algebra.EssFiniteType E F := .of_comp B E F
  haveI : Algebra.FormallySmooth E F := Algebra.FormallySmooth.of_perfectField
  haveI : Algebra.FormallySmooth B E := .of_isLocalization (nonZeroDivisors B)
  haveI : IsSmoothAt B (⊥ : Ideal C) := Algebra.FormallySmooth.comp B E F
  obtain ⟨f, hf, hs⟩ := IsSmoothAt.exists_notMem_smooth B (⊥ : Ideal C)
  refine ⟨f, by simpa using hf, fun c hc δ hδ => ?_⟩
  letI a1 : Algebra B (DualNumber k) := hδ.toDual.toRingHom.toAlgebra
  letI a2 : Algebra B k := (c.comp i).toRingHom.toAlgebra
  let cf : Localization.Away f →+* k :=
    IsLocalization.Away.lift f (g := c.toRingHom) (isUnit_iff_ne_zero.mpr hc)
  have hcf : ∀ a : C, cf (algebraMap C _ a) = c a := fun a => IsLocalization.Away.lift_eq _ _ _
  have hcB : ∀ b : B, cf (algebraMap B _ b) = algebraMap B k b := fun b => by
    rw [IsScalarTower.algebraMap_apply B C]; exact hcf _
  let cfB : Localization.Away f →ₐ[B] k := AlgHom.mk' cf (fun b a => by
    rw [Algebra.smul_def, map_mul, hcB, Algebra.smul_def])
  let g : DualNumber k →ₐ[B] k := AlgHom.mk' (TrivSqZeroExt.fstHom k k k).toRingHom (fun b a => by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1; exact hδ.toDual_fst b)
  have hg : Function.Surjective g := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hn : IsNilpotent (RingHom.ker (g : DualNumber k →+* k)) := nilp _ fun a ha => ha
  let L := Algebra.FormallySmooth.liftOfSurjective cfB g hg hn
  have hL : ∀ a, (L a).fst = cf a := fun a =>
    Algebra.FormallySmooth.liftOfSurjective_apply cfB g hg hn a
  have hLB : ∀ b : B, L (algebraMap C _ (i b)) = hδ.toDual b := fun b => by
    have : algebraMap C (Localization.Away f) (i b) = algebraMap B _ b :=
      (IsScalarTower.algebraMap_apply B C _ b).symm
    rw [this, L.commutes]; rfl
  have hLk : ∀ r : k, L (algebraMap C _ (algebraMap k C r)) = algebraMap k _ r := fun r => by
    rw [← i.commutes r, hLB, AlgHom.commutes]
  let Φ : C →ₐ[k] DualNumber k := AlgHom.mk' (L.toRingHom.comp (algebraMap C _)) (fun r a => by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1; exact hLk r)
  have hΦ : (TrivSqZeroExt.fstHom k k k).comp Φ = c := by
    ext a; exact (hL _).trans (hcf a)
  refine ⟨_, hΦ ▸ isPtDer_of_dual Φ, fun b => ?_⟩
  exact (congrArg TrivSqZeroExt.snd (hLB b)).trans (hδ.toDual_snd b)

end CubicGIT
