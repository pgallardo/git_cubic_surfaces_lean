import GITCubicSurfaces.Luna.Chart

/-!
# The chart is smooth

Blueprint M8.2. Where the coefficient `f_m` is nonzero, `ringA` is a retract of a localized
polynomial ring, by `f ↦ f / f_m`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

namespace ChartData
variable {D : ChartData k}

variable (D) in
/-- The part of the chart where `f_m ≠ 0`. -/
abbrev Xm (m : Mon3) : Type u := {f : D.XI // coeffs f.1 m ≠ 0}

lemma T_self (m : Mon3) (f : D.XI) : (D.T m m).1 f = coeffs f.1 m ^ D.d / evalAt D.I f.1 := by
  rw [T_apply, ← pow_succ', Nat.sub_add_cancel D.hd]

lemma T_self_ne (m : Mon3) (f : D.Xm m) : (D.T m m).1 f.1 ≠ 0 := by
  rw [T_self]; exact div_ne_zero (pow_ne_zero _ f.2) f.1.2

variable (D) in
/-- Restrictions of functions of `ringA`, with powers of `T m m` in the denominator. -/
noncomputable def ringAm (m : Mon3) : Subalgebra k (D.Xm m → k) where
  carrier := {F | ∃ (n : ℕ) (G : D.ringA), ∀ f, F f * (D.T m m).1 f.1 ^ n = G.1 f.1}
  mul_mem' := by
    rintro F G ⟨n, P, hP⟩ ⟨l, Q, hQ⟩
    refine ⟨n + l, P * Q, fun x => ?_⟩
    change _ = P.1 x.1 * Q.1 x.1
    rw [← hP, ← hQ, Pi.mul_apply]; ring
  add_mem' := by
    rintro F G ⟨n, P, hP⟩ ⟨l, Q, hQ⟩
    refine ⟨n + l, P * D.T m m ^ l + Q * D.T m m ^ n, fun x => ?_⟩
    change _ = P.1 x.1 * (D.T m m).1 x.1 ^ l + Q.1 x.1 * (D.T m m).1 x.1 ^ n
    rw [← hP, ← hQ, Pi.add_apply]; ring
  algebraMap_mem' r := ⟨0, algebraMap k _ r, fun x => by simp⟩

/-- Restriction. -/
noncomputable def resAm (m : Mon3) : D.ringA →ₐ[k] D.ringAm m where
  toFun F := ⟨fun f => F.1 f.1, 0, F, fun f => by simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma isLocalization_ringAm (m : Mon3) :
    letI := (resAm (D := D) m).toRingHom.toAlgebra
    IsLocalization.Away (D.T m m) (D.ringAm m) := by
  letI := (resAm (D := D) m).toRingHom.toAlgebra
  have ha : ∀ (F : D.ringA) x, (algebraMap D.ringA (D.ringAm m) F).1 x = F.1 x.1 := fun F x => rfl
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine IsUnit.of_mul_eq_one ⟨fun f => ((D.T m m).1 f.1 ^ n)⁻¹, n, 1, fun f =>
      inv_mul_cancel₀ (pow_ne_zero _ (T_self_ne m f))⟩ (Subtype.ext (funext fun x => ?_))
    change (D.T m m).1 x.1 ^ n * ((D.T m m).1 x.1 ^ n)⁻¹ = 1
    exact mul_inv_cancel₀ (pow_ne_zero _ (T_self_ne m x))
  · rintro ⟨F, n, G, hG⟩
    exact ⟨⟨G, ⟨D.T m m ^ n, n, rfl⟩⟩, Subtype.ext (funext fun x => hG x)⟩
  · intro P Q h
    refine ⟨⟨D.T m m, 1, pow_one _⟩, Subtype.ext (funext fun x => ?_)⟩
    change (D.T m m).1 x * P.1 x = (D.T m m).1 x * Q.1 x
    by_cases hz : coeffs x.1 m = 0
    · rw [T_self, hz, zero_pow D.hd.ne']; simp
    · exact congrArg _ (congrFun (congrArg Subtype.val h) ⟨x, hz⟩)

variable (D) in
/-- Coordinates and denominator of the chart. -/
abbrev cm (m : Mon3) : D.Xm m → Mon3 → k := fun f => coeffs f.1.1

variable (D) in
noncomputable abbrev qm (m : Mon3) : MvPolynomial Mon3 k := D.I * X m

lemma qm_ne (m : Mon3) (f : D.Xm m) : eval (D.cm m f) (D.qm m) ≠ 0 := by
  rw [map_mul, eval_X]; exact mul_ne_zero f.1.2 f.2

lemma qm_surj (m : Mon3) (z : Mon3 → k) (hz : eval z (D.qm m) ≠ 0) : ∃ f, D.cm m f = z := by
  rw [map_mul, eval_X] at hz
  have h := coeffs_formOf z
  refine ⟨⟨⟨formOf z, ?_⟩, ?_⟩, h⟩
  · change eval (coeffs (formOf z)) D.I ≠ 0
    rw [h]; exact left_ne_zero_of_mul hz
  · change coeffs (formOf z) m ≠ 0
    rw [h]; exact right_ne_zero_of_mul hz

/-- Dividing by the coefficient `f_m`. -/
noncomputable def norm (m : Mon3) (f : D.Xm m) : D.Xm m :=
  ⟨⟨(coeffs f.1.1 m)⁻¹ • f.1.1, by
    rw [evalAt_smul D.hI]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero f.2)) f.1.2⟩, by
    change coeffs ((coeffs f.1.1 m)⁻¹ • f.1.1) m ≠ 0
    rw [coeffs_smul]; simp [f.2]⟩

lemma coeffs_norm (m : Mon3) (f : D.Xm m) (j : Mon3) :
    coeffs (norm m f).1.1 j = coeffs f.1.1 j / coeffs f.1.1 m := by
  change coeffs ((coeffs f.1.1 m)⁻¹ • f.1.1) j = _
  rw [coeffs_smul]; simp [div_eq_inv_mul]

lemma ringAm_le (m : Mon3) : D.ringAm m ≤ fnAway (D.cm m) (D.qm m) := by
  rintro F ⟨n, G, hG⟩
  obtain ⟨l, P, -, hP⟩ := G.2
  -- `F = P I^n / (I^l f_m^{dn})`
  have h1 : (fun f : D.Xm m => (evalAt D.I f.1.1)⁻¹) ∈ fnAway (D.cm m) (D.qm m) := by
    refine ⟨1, X m, fun f => ?_⟩
    have := f.1.2
    simp only [evalAt] at this
    rw [pow_one, map_mul, eval_X]; exact inv_mul_cancel_left₀ this _
  have h2 : (fun f : D.Xm m => (coeffs f.1.1 m)⁻¹) ∈ fnAway (D.cm m) (D.qm m) := by
    refine ⟨1, D.I, fun f => ?_⟩
    rw [pow_one, map_mul, eval_X, mul_comm (eval _ _)]; exact inv_mul_cancel_left₀ f.2 _
  have h3 := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (poly_mem (P * D.I ^ n)) (Subalgebra.pow_mem _ h1 l))
    (Subalgebra.pow_mem _ h2 (D.d * n))
  convert h3 using 1
  funext f
  have h4 := hG f
  have h5 := hP f.1
  have h6 := f.1.2
  have h7 := f.2
  rw [T_self, ] at h4
  simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow]
  change F f = evalAt P f.1.1 * evalAt D.I f.1.1 ^ n * _ ^ l * _
  rw [← h5, ← h4, div_pow, ← pow_mul]
  have e1 : (evalAt D.I f.1.1 ^ n) ≠ 0 := pow_ne_zero _ h6
  have e2 : (evalAt D.I f.1.1 ^ l) ≠ 0 := pow_ne_zero _ h6
  have e3 : (coeffs f.1.1 m ^ (D.d * n)) ≠ 0 := pow_ne_zero _ h7
  rw [inv_pow, inv_pow]
  field_simp

lemma norm_mem (m : Mon3) {G : D.Xm m → k} (hG : G ∈ fnAway (D.cm m) (D.qm m)) :
    (fun f => G (norm m f)) ∈ D.ringAm m := by
  obtain ⟨n, P, hP⟩ := hG
  have h1 : (fun f => eval (D.cm m (norm m f)) P) ∈ D.ringAm m := by
    refine eval_mem _ (fun f => D.cm m (norm m f)) (fun j => ?_) P
    refine (show ∃ (n : ℕ) (G : D.ringA), ∀ f, _ from ⟨1, D.T m j, fun f => ?_⟩)
    change coeffs (norm m f).1.1 j * _ = _
    rw [coeffs_norm, T_self, T_apply, pow_one]
    have := f.2
    have := f.1.2
    rw [← Nat.sub_add_cancel D.hd, pow_succ, Nat.add_sub_cancel]
    field_simp
  have h2 : (fun f => (D.T m m).1 f.1) ∈ D.ringAm m := (resAm m (D.T m m)).2
  have h3 := Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ h2 n)
  convert h3 using 1
  funext f
  have h4 := hP (norm m f)
  have h5 : eval (D.cm m (norm m f)) (D.qm m) = ((D.T m m).1 f.1)⁻¹ := by
    rw [map_mul, eval_X]
    change evalAt D.I ((coeffs f.1.1 m)⁻¹ • f.1.1) * coeffs (norm m f).1.1 m = _
    rw [coeffs_norm, div_self f.2, mul_one, evalAt_smul D.hI, T_self, inv_div, inv_pow, mul_comm]; exact (div_eq_mul_inv _ _).symm
  rw [h5, inv_pow] at h4
  change G (norm m f) = eval (D.cm m (norm m f)) P * (D.T m m).1 f.1 ^ n
  rw [← h4, inv_mul_cancel_right₀ (pow_ne_zero _ (T_self_ne m f))]

/-- The retraction. -/
noncomputable def retr (m : Mon3) : fnAway (D.cm m) (D.qm m) →ₐ[k] D.ringAm m where
  toFun G := ⟨fun f => G.1 (norm m f), norm_mem m G.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma retr_incl (m : Mon3) : (retr m).comp (Subalgebra.inclusion (ringAm_le m)) =
    AlgHom.id k (D.ringAm m) := by
  ext F f
  obtain ⟨n, G, hG⟩ := F.2
  change F.1 (norm m f) = F.1 f
  have h1 := hG f
  have h2 := hG (norm m f)
  have hs : ∀ G : D.ringA, G.1 (norm m f).1 = G.1 f.1 := fun G =>
    ringA_scale G f.1 (norm m f).1 (inv_ne_zero f.2) rfl
  rw [hs, hs, ← h1] at h2
  exact mul_right_cancel₀ (pow_ne_zero _ (T_self_ne m f)) h2

lemma ringAm_smooth [Infinite k] (m : Mon3) : Algebra.Smooth k (D.ringAm m) := by
  haveI := fnAway_finiteType (qm_ne (D := D) m) (qm_surj m)
  haveI := fnAway_formallySmooth (qm_ne (D := D) m) (qm_surj m)
  haveI : Algebra.FiniteType k (D.ringAm m) := .of_surjective (retr m) fun F =>
    ⟨Subalgebra.inclusion (ringAm_le m) F, DFunLike.congr_fun (retr_incl m) F⟩
  exact ⟨Algebra.FormallySmooth.of_retract _ _ (retr_incl m), Algebra.FinitePresentation.of_finiteType.mp this⟩

lemma span_T : Ideal.span (Set.range fun m => D.T m m) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  letI := Ideal.Quotient.field M
  obtain ⟨m, hm⟩ := exists_T_ne_zero (Ideal.Quotient.mkₐ k M)
  exact hm (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨m, rfl⟩)))

instance ringA_smooth [Infinite k] : Algebra.Smooth k D.ringA := by
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget.ofIsLocalization RingHom.Smooth.respectsIso
    (algebraMap k D.ringA) (Set.range fun m => D.T m m) span_T fun r => ?_
  obtain ⟨_, m, rfl⟩ := r
  letI := (resAm (D := D) m).toRingHom.toAlgebra
  refine ⟨D.ringAm m, inferInstance, inferInstance, isLocalization_ringAm m, ?_⟩
  have := ringAm_smooth (D := D) m
  rw [← RingHom.smooth_algebraMap] at this
  exact this

end ChartData
end CubicGIT
