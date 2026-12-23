import GITCubicSurfaces.Singular.Cone
import GITCubicSurfaces.Singular.Series

/-!
# Recognizing `A₁` and `A₂`

Blueprint item M4.5. No project axiom is used.
-/

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- The local equation of `w Q + c` at `[0:0:0:1]` is `Q + c`. -/
lemma localEq_eq {M : Matrix (Fin 4) (Fin 4) k} {f : CubicForm k} {Q c : MvPolynomial (Fin 3) k}
    (h : IsCone (subst M f.1) Q c) : localEq M f = ((Q + c : MvPolynomial (Fin 3) k) : Ser k) := by
  have hr : ∀ p : MvPolynomial (Fin 3) k,
      aeval ![X 0, X 1, X 2, (1 : MvPolynomial (Fin 3) k)] (rename Fin.castSucc p) = p := by
    intro p
    rw [aeval_rename]
    have : (![X 0, X 1, X 2, (1 : MvPolynomial (Fin 3) k)] ∘ Fin.castSucc) = X := by
      funext i; fin_cases i <;> rfl
    rw [this, aeval_X_left_apply]
  rw [localEq, h.eq, map_add, map_mul, hr, hr, aeval_X]
  simp

lemma coe_mem_mm_pow {c : MvPolynomial (Fin 3) k} {n : ℕ} (hc : c.IsHomogeneous n) :
    (c : Ser k) ∈ mm k ^ n := by
  have h1 : c ∈ MvPolynomial.idealOfVars (Fin 3) k ^ n := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff]
    intro m hm
    by_contra hlt
    exact mem_support_iff.mp hm (hc.coeff_eq_zero (by omega))
  have h2 := Ideal.mem_map_of_mem (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 3) (R := k)) h1
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h2
  have h3 : Set.range (⇑(MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 3) (R := k)) ∘ X) =
      Set.range MvPowerSeries.X := by
    congr 1; funext i; simp
  rw [h3] at h2
  simpa using h2

lemma isTypeA_of_cone [IsAlgClosed k] [CharZero k] {f : CubicForm k} {M : Matrix (Fin 4) (Fin 4) k}
    (hM : M.det ≠ 0) (n : ℕ) (hn : n + 1 ≤ 3) (u₀ : k) {c : MvPolynomial (Fin 3) k}
    (hc : c.IsHomogeneous 3)
    (hloc : localEq M f = MvPowerSeries.X 0 * MvPowerSeries.X 1 +
      MvPowerSeries.X 2 ^ (n + 1) * MvPowerSeries.C u₀ + (c : Ser k))
    (hne : u₀ + MvPowerSeries.coeff (Finsupp.single 2 (n + 1)) (c : Ser k) ≠ 0) :
    IsTypeA n f (M 3) := by
  obtain ⟨a, ha, b, hb, u, hu⟩ := exists_factor (n + 1) hn (MvPowerSeries.C u₀) (coe_mem_mm_pow hc)
  -- the unit
  have hu0 : MvPowerSeries.constantCoeff u ≠ 0 := by
    have hX : ∀ (i : Fin 3) (s : Ser k), i ≠ 2 →
        MvPowerSeries.coeff (Finsupp.single 2 (n + 1)) (MvPowerSeries.X i * s) = 0 := by
      intro i s hi
      exact MvPowerSeries.X_dvd_iff.mp ⟨s, rfl⟩ _ (Finsupp.single_eq_of_ne hi)
    have hZ : ∀ s : Ser k, MvPowerSeries.coeff (Finsupp.single 2 (n + 1))
        (MvPowerSeries.X 2 ^ (n + 1) * s) = MvPowerSeries.constantCoeff s := by
      intro s
      have := MvPowerSeries.coeff_add_monomial_mul (Finsupp.single (2 : Fin 3) (n + 1)) 0 s (1 : k)
      rw [add_zero, one_mul, ← MvPowerSeries.X_pow_eq] at this
      rw [this, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hab : MvPowerSeries.coeff (Finsupp.single 2 (n + 1)) (a * b) = 0 :=
      coeff_eq_zero_of_mem_pow (n := 4)
        (by rw [show 4 = 2 + 2 from rfl, pow_add]; exact Ideal.mul_mem_mul ha hb)
        (by rw [Finsupp.degree_single]; omega)
    have e : (MvPowerSeries.X 0 + a) * (MvPowerSeries.X 1 + b) + MvPowerSeries.X 2 ^ (n + 1) * u =
        MvPowerSeries.X 0 * (MvPowerSeries.X 1 + b) + MvPowerSeries.X 1 * a + a * b +
          MvPowerSeries.X 2 ^ (n + 1) * u := by ring
    have h := congrArg (MvPowerSeries.coeff (Finsupp.single 2 (n + 1))) hu
    rw [e] at h
    simp only [map_add] at h
    rw [hX 0 _ (by decide), hX 0 _ (by decide), hX 1 _ (by decide), hab, hZ, hZ,
      MvPowerSeries.constantCoeff_C] at h
    intro h0
    apply hne
    rw [h0] at h
    linear_combination h
  obtain ⟨v, hv⟩ := exists_root_of_unit (n + 1) (Nat.succ_pos n) u hu0
  have hv0 : MvPowerSeries.constantCoeff v ≠ 0 := by
    intro h0
    apply hu0
    rw [← hv, map_pow, h0, zero_pow (Nat.succ_ne_zero n)]
  refine ⟨M, isUnit_iff_ne_zero.mpr hM, rfl, ?_⟩
  refine quotient_equiv ![MvPowerSeries.X 0 + a, MvPowerSeries.X 1 + b, v * MvPowerSeries.X 2]
    ![1, 1, MvPowerSeries.constantCoeff v] ?_ ?_ (n + 1) ?_
  · intro i; fin_cases i <;> simp [hv0]
  · intro i
    fin_cases i
    · simpa using ha
    · simpa using hb
    · have : v * MvPowerSeries.X 2 - MvPowerSeries.C (MvPowerSeries.constantCoeff v) *
          MvPowerSeries.X 2 = (v - MvPowerSeries.C (MvPowerSeries.constantCoeff v)) *
            (MvPowerSeries.X 2 : Ser k) := by ring
      change v * MvPowerSeries.X 2 - MvPowerSeries.C (MvPowerSeries.constantCoeff v) *
          MvPowerSeries.X 2 ∈ mm k ^ 2
      rw [this, pow_two]
      exact Ideal.mul_mem_mul (mem_mm_iff.mpr (by simp)) (X_mem_mm 2)
  · rw [hloc, hu]
    simp only [Matrix.cons_val, mul_pow, hv]
    ring

/-- A singular point with quadratic part `XY + Z²` is of type `A₁`. -/
theorem isTypeA_one [IsAlgClosed k] [CharZero k] {f : CubicForm k} {M : Matrix (Fin 4) (Fin 4) k}
    (hM : M.det ≠ 0) {c : MvPolynomial (Fin 3) k}
    (h : IsCone (subst M f.1) (X 0 * X 1 + X 2 ^ 2) c) : IsTypeA 1 f (M 3) := by
  refine isTypeA_of_cone hM 1 (by norm_num) 1 h.hc ?_ ?_
  · rw [localEq_eq h]; simp
  · rw [MvPolynomial.coeff_coe, h.hc.coeff_eq_zero (by simp)]; simp

/-- A singular point with quadratic part `XY` and nonzero `Z³` coefficient is of type `A₂`. -/
theorem isTypeA_two [IsAlgClosed k] [CharZero k] {f : CubicForm k} {M : Matrix (Fin 4) (Fin 4) k}
    (hM : M.det ≠ 0) {c : MvPolynomial (Fin 3) k}
    (h : IsCone (subst M f.1) (X 0 * X 1) c) (hc : eval ![0, 0, 1] c ≠ 0) : IsTypeA 2 f (M 3) := by
  refine isTypeA_of_cone hM 2 le_rfl 0 h.hc ?_ ?_
  · rw [localEq_eq h]; simp
  · have e : (![0, 0, 1] : Fin 3 → k) = Pi.single 2 1 := by funext i; fin_cases i <;> rfl
    rwa [zero_add, MvPolynomial.coeff_coe, ← eval_single h.hc, ← e]

end CubicGIT
