import GITCubicSurfaces.Luna.Points

/-!
# Algebras of functions given by polynomials with one denominator

Blueprint M8.2 and M8.3, general part. Rings are modelled as algebras of functions `Z → k` on an
explicit set of points, so that group actions are precompositions.
-/

set_option linter.style.haveILetI false

open MvPolynomial

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- A group acting on `Z` acts on a stable algebra of functions. -/
@[reducible] def actOn {G Z : Type u} [Group G] [MulAction G Z] (R : Subalgebra k (Z → k))
    (h : ∀ g : G, ∀ F ∈ R, (fun x => F (g⁻¹ • x)) ∈ R) : MulSemiringAction G R where
  smul g F := ⟨fun x => F.1 (g⁻¹ • x), h g _ F.2⟩
  one_smul F := Subtype.ext (funext fun x => by change F.1 ((1 : G)⁻¹ • x) = _; simp)
  mul_smul g g' F := Subtype.ext (funext fun x => by
    change F.1 ((g * g')⁻¹ • x) = F.1 (g'⁻¹ • g⁻¹ • x); rw [mul_inv_rev, mul_smul])
  smul_zero g := rfl
  smul_add g F F' := rfl
  smul_one g := rfl
  smul_mul g F F' := rfl

/-- Evaluation at a point of `Z`. -/
def evPt {Z : Type u} (R : Subalgebra k (Z → k)) (x : Z) : R →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : Z => k) x).comp R.val

lemma evPt_apply {Z : Type u} (R : Subalgebra k (Z → k)) (x : Z) (F : R) : evPt R x F = F.1 x := rfl

section
variable {ι : Type*} {Z : Type u} (c : Z → ι → k) (q : MvPolynomial ι k)

/-- Functions `P / qⁿ` on `Z`, where `Z` has coordinates `c`. -/
def fnAway : Subalgebra k (Z → k) where
  carrier := {F | ∃ (n : ℕ) (P : MvPolynomial ι k), ∀ x, F x * eval (c x) q ^ n = eval (c x) P}
  mul_mem' := by
    rintro F G ⟨n, P, hP⟩ ⟨m, Q, hQ⟩
    refine ⟨n + m, P * Q, fun x => ?_⟩
    rw [map_mul, ← hP, ← hQ, Pi.mul_apply]; ring
  add_mem' := by
    rintro F G ⟨n, P, hP⟩ ⟨m, Q, hQ⟩
    refine ⟨n + m, P * q ^ m + Q * q ^ n, fun x => ?_⟩
    rw [map_add, map_mul, map_mul, ← hP, ← hQ, Pi.add_apply, map_pow, map_pow]; ring
  algebraMap_mem' r := ⟨0, C r, fun x => by simp⟩

variable {c q}

lemma poly_mem (P : MvPolynomial ι k) : (fun x => eval (c x) P) ∈ fnAway c q :=
  ⟨0, P, fun x => by simp⟩

lemma inv_mem (hq : ∀ x, eval (c x) q ≠ 0) : (fun x => (eval (c x) q)⁻¹) ∈ fnAway c q :=
  ⟨1, 1, fun x => by simp [hq x]⟩

variable (c q) in
/-- Polynomials as functions. -/
noncomputable def fnPoly : MvPolynomial ι k →ₐ[k] fnAway c q :=
  MvPolynomial.aeval fun i => ⟨fun x => c x i, by
    have := poly_mem (c := c) (q := q) (X i); simpa only [eval_X] using this⟩

lemma fnPoly_apply (P : MvPolynomial ι k) (x : Z) : (fnPoly c q P).1 x = eval (c x) P := by
  have : (evPt (fnAway c q) x).comp (fnPoly c q) = MvPolynomial.aeval (c x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [fnPoly, evPt_apply]
  have h := DFunLike.congr_fun this P
  rw [MvPolynomial.aeval_eq_eval] at h; exact h

/-- The function algebra is the localization of the polynomial ring. -/
lemma isLocalization_fnAway [Infinite k] (hq : ∀ x, eval (c x) q ≠ 0)
    (hs : ∀ z, eval z q ≠ 0 → ∃ x, c x = z) :
    letI := (fnPoly c q).toRingHom.toAlgebra
    IsLocalization.Away q (fnAway c q) := by
  letI := (fnPoly c q).toRingHom.toAlgebra
  have ha : ∀ P x, (algebraMap (MvPolynomial ι k) (fnAway c q) P).1 x = eval (c x) P :=
    fun P x => fnPoly_apply P x
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine IsUnit.of_mul_eq_one (⟨_, inv_mem hq⟩ ^ n) (Subtype.ext (funext fun x => ?_))
    change (algebraMap (MvPolynomial ι k) (fnAway c q) (q ^ n)).1 x * ((eval (c x) q)⁻¹) ^ n = 1
    rw [ha, map_pow, ← mul_pow, mul_inv_cancel₀ (hq x), one_pow]
  · rintro ⟨F, n, P, hP⟩
    refine ⟨⟨P, ⟨q ^ n, n, rfl⟩⟩, Subtype.ext (funext fun x => ?_)⟩
    change F x * (algebraMap (MvPolynomial ι k) (fnAway c q) (q ^ n)).1 x = _
    rw [ha, ha, map_pow, hP]
  · intro P Q h
    refine ⟨⟨q, 1, pow_one q⟩, ?_⟩
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_mul]
    by_cases hz : eval z q = 0
    · simp [hz]
    · obtain ⟨x, rfl⟩ := hs z hz
      have := congrFun (congrArg Subtype.val h) x
      rw [ha, ha] at this
      rw [this]

lemma fnAway_finiteType [Infinite k] [Finite ι] (hq : ∀ x, eval (c x) q ≠ 0)
    (hs : ∀ z, eval z q ≠ 0 → ∃ x, c x = z) : Algebra.FiniteType k (fnAway c q) := by
  letI := (fnPoly c q).toRingHom.toAlgebra
  haveI := isLocalization_fnAway hq hs
  haveI : IsScalarTower k (MvPolynomial ι k) (fnAway c q) :=
    .of_algebraMap_eq fun r => ((fnPoly c q).commutes r).symm
  haveI : Algebra.FiniteType (MvPolynomial ι k) (fnAway c q) :=
    IsLocalization.finiteType_of_monoid_fg (.powers q) _
  exact .trans (S := MvPolynomial ι k) inferInstance this

lemma fnAway_formallySmooth [Infinite k] (hq : ∀ x, eval (c x) q ≠ 0)
    (hs : ∀ z, eval z q ≠ 0 → ∃ x, c x = z) : Algebra.FormallySmooth k (fnAway c q) := by
  letI := (fnPoly c q).toRingHom.toAlgebra
  haveI := isLocalization_fnAway hq hs
  haveI : IsScalarTower k (MvPolynomial ι k) (fnAway c q) :=
    .of_algebraMap_eq fun r => ((fnPoly c q).commutes r).symm
  haveI : Algebra.FormallySmooth (MvPolynomial ι k) (fnAway c q) := .of_isLocalization (.powers q)
  exact .comp k (MvPolynomial ι k) _

lemma fnAway_isDomain [Infinite k] (h0 : q ≠ 0) (hq : ∀ x, eval (c x) q ≠ 0)
    (hs : ∀ z, eval z q ≠ 0 → ∃ x, c x = z) : IsDomain (fnAway c q) := by
  letI := (fnPoly c q).toRingHom.toAlgebra
  haveI := isLocalization_fnAway hq hs
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (R := MvPolynomial ι k) (M := .powers q) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0)

/-- Points of the function algebra with values in a `k`-algebra `R`. -/
lemma fnAway_point {R : Type u} [CommRing R] [Algebra k R] (Φ : fnAway c q →ₐ[k] R)
    (F : fnAway c q) (n : ℕ) (P : MvPolynomial ι k) (h : ∀ x, F.1 x * eval (c x) q ^ n = eval (c x) P) :
    Φ F * (MvPolynomial.aeval (fun i => Φ (fnPoly c q (X i))) q) ^ n =
      MvPolynomial.aeval (fun i => Φ (fnPoly c q (X i))) P := by
  have h1 : ∀ Q, MvPolynomial.aeval (fun i => Φ (fnPoly c q (X i))) Q = Φ (fnPoly c q Q) := by
    intro Q
    have : MvPolynomial.aeval (fun i => Φ (fnPoly c q (X i))) = Φ.comp (fnPoly c q) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    rw [this]; rfl
  rw [h1, h1, ← map_pow, ← map_mul]
  congr 1
  apply Subtype.ext; funext x
  change F.1 x * ((fnPoly c q q).1 x) ^ n = _
  rw [fnPoly_apply, fnPoly_apply, h]

/-- Algebra maps from the function algebra are determined by the coordinates. -/
lemma fnAway_ext [Infinite k] (hq : ∀ x, eval (c x) q ≠ 0) (hs : ∀ z, eval z q ≠ 0 → ∃ x, c x = z)
    {R : Type u} [CommRing R] [Algebra k R] {Φ Ψ : fnAway c q →ₐ[k] R}
    (h : ∀ i, Φ (fnPoly c q (X i)) = Ψ (fnPoly c q (X i))) : Φ = Ψ := by
  letI := (fnPoly c q).toRingHom.toAlgebra
  haveI := isLocalization_fnAway hq hs
  have h1 : Φ.comp (fnPoly c q) = Ψ.comp (fnPoly c q) := MvPolynomial.algHom_ext h
  have h2 : Φ.toRingHom = Ψ.toRingHom := IsLocalization.ringHom_ext (.powers q)
    (RingHom.ext fun P => DFunLike.congr_fun h1 P)
  exact AlgHom.ext fun F => DFunLike.congr_fun h2 F

/-- Tangent vectors in coordinates. -/
lemma fnAway_exists_dual [Infinite k] (hq : ∀ x, eval (c x) q ≠ 0)
    (hs : ∀ z, eval z q ≠ 0 → ∃ x, c x = z) (x : Z) (w : ι → k) :
    ∃ Φ : fnAway c q →ₐ[k] DualNumber k, (∀ F, (Φ F).fst = F.1 x) ∧
      ∀ i, Φ (fnPoly c q (X i)) = TrivSqZeroExt.inl (c x i) + TrivSqZeroExt.inr (w i) := by
  letI := (fnPoly c q).toRingHom.toAlgebra
  haveI := isLocalization_fnAway hq hs
  let Ψ : MvPolynomial ι k →ₐ[k] DualNumber k :=
    MvPolynomial.aeval fun i => TrivSqZeroExt.inl (c x i) + TrivSqZeroExt.inr (w i)
  have hfst : (TrivSqZeroExt.fstHom k k k).comp Ψ = MvPolynomial.aeval (c x) := by
    apply MvPolynomial.algHom_ext; intro i; simp [Ψ]
  have hu : IsUnit (Ψ.toRingHom q) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have := DFunLike.congr_fun hfst q
    rw [MvPolynomial.aeval_eq_eval] at this
    exact isUnit_iff_ne_zero.mpr (by rw [show (Ψ.toRingHom q).fst = _ from this]; exact hq x)
  let Φ₀ : fnAway c q →+* DualNumber k := IsLocalization.Away.lift q hu
  have h0 : ∀ P, Φ₀ (fnPoly c q P) = Ψ P := fun P => IsLocalization.Away.lift_eq q hu P
  let Φ : fnAway c q →ₐ[k] DualNumber k := AlgHom.mk' Φ₀ fun r F => by
    have h1 : r • F = fnPoly c q (C r) * F := by
      rw [show fnPoly c q (C r) = algebraMap k _ r from (fnPoly c q).commutes r, Algebra.smul_def]
    rw [h1, map_mul, h0, show Ψ (C r) = algebraMap k _ r from Ψ.commutes r, Algebra.smul_def]
  have hX : ∀ i, Φ (fnPoly c q (X i)) = TrivSqZeroExt.inl (c x i) + TrivSqZeroExt.inr (w i) := fun i =>
    (h0 (X i)).trans (MvPolynomial.aeval_X _ _)
  refine ⟨Φ, fun F => ?_, hX⟩
  have : (TrivSqZeroExt.fstHom k k k).comp Φ = evPt _ x := by
    apply fnAway_ext hq hs
    intro i
    rw [AlgHom.comp_apply, hX, evPt_apply, fnPoly_apply]
    simp
  exact DFunLike.congr_fun this F

/-- Points of the function algebra are points of `Z`. -/
lemma fnAway_exists_pt (hq : ∀ x, eval (c x) q ≠ 0) (hs : ∀ z, eval z q ≠ 0 → ∃ x, c x = z)
    (Φ : fnAway c q →ₐ[k] k) : ∃ x, Φ = evPt _ x := by
  have hu : MvPolynomial.aeval (fun i => Φ (fnPoly c q (X i))) q ≠ 0 := by
    have := fnAway_point Φ ⟨_, inv_mem hq⟩ 1 1 (fun x => by simp [hq x])
    intro h
    rw [h] at this; simp at this
  obtain ⟨x, hx⟩ := hs (fun i => Φ (fnPoly c q (X i))) (by rwa [MvPolynomial.aeval_eq_eval] at hu)
  refine ⟨x, AlgHom.ext fun F => ?_⟩
  obtain ⟨n, P, hP⟩ := F.2
  have h1 := fnAway_point Φ F n P hP
  rw [← hx, MvPolynomial.aeval_eq_eval] at h1
  rw [evPt_apply]
  exact mul_right_cancel₀ (pow_ne_zero n (hq x)) (h1.trans (hP x).symm)
end

/-- Values of polynomials in elements of `R` lie in `R`. -/
lemma eval_mem {Z : Type u} {ι : Type*} (R : Subalgebra k (Z → k)) (z : Z → ι → k)
    (hz : ∀ i, (fun x => z x i) ∈ R) (P : MvPolynomial ι k) : (fun x => eval (z x) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact R.algebraMap_mem a
  | add p q hp hq => simp only [map_add]; exact R.add_mem hp hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact R.mul_mem hp (hz i)

/-- Pulling back along a map given by functions in `R`. -/
lemma comp_mem {Z Z' : Type u} {ι : Type*} {c : Z → ι → k} {q : MvPolynomial ι k}
    (R : Subalgebra k (Z' → k)) (τ : Z' → Z) (hq : ∀ x, eval (c x) q ≠ 0)
    (hz : ∀ i, (fun x => c (τ x) i) ∈ R) (hi : (fun x => (eval (c (τ x)) q)⁻¹) ∈ R)
    {F : Z → k} (hF : F ∈ fnAway c q) : (fun x => F (τ x)) ∈ R := by
  obtain ⟨n, P, hP⟩ := hF
  have h := R.mul_mem (eval_mem R (fun x => c (τ x)) hz P) (R.pow_mem hi n)
  convert h using 1
  funext x
  change _ = eval (c (τ x)) P * ((eval (c (τ x)) q)⁻¹) ^ n
  rw [← hP, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ (hq _))]

end CubicGIT
