import GITCubicSurfaces.Singular.Positive

/-!
# Excluding type `A_n`

Blueprint items M4.6 to M4.9. The proof restricts power series to lines through the origin:
`jet v` sends `X_j` to `v_j T`. An isomorphism of the complete local rings gives a relation between
the quadratic parts, up to linear isomorphisms, and in one case also a relation in degree three.
No project axiom is used.
-/

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-! ### Restriction to a line -/

lemma hasSubst_line (v : Fin 3 → k) : MvPowerSeries.HasSubst
    (fun j => (PowerSeries.X * PowerSeries.C (v j) : PowerSeries k)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by
    change PowerSeries.constantCoeff (PowerSeries.X * PowerSeries.C (v j)) = 0
    simp

/-- Restriction of a power series to the line spanned by `v`. -/
noncomputable def jet (v : Fin 3 → k) : Ser k →ₐ[k] PowerSeries k :=
  MvPowerSeries.substAlgHom (hasSubst_line v)

lemma jet_X (v : Fin 3 → k) (j : Fin 3) :
    jet v (MvPowerSeries.X j) = PowerSeries.X * PowerSeries.C (v j) :=
  MvPowerSeries.substAlgHom_X (hasSubst_line v) j

lemma jet_coe (v : Fin 3 → k) (p : MvPolynomial (Fin 3) k) :
    jet v (p : Ser k) = aeval (fun j => (PowerSeries.X * PowerSeries.C (v j) : PowerSeries k)) p :=
  MvPowerSeries.substAlgHom_coe (hasSubst_line v) p

lemma constantCoeff_jet (v : Fin 3 → k) (p : Ser k) :
    PowerSeries.constantCoeff (jet v p) = MvPowerSeries.constantCoeff p := by
  obtain ⟨s, hs⟩ := exists_eq_sum_X (f := p - MvPowerSeries.C (MvPowerSeries.constantCoeff p))
    (by simp)
  have h1 : p = MvPowerSeries.C (MvPowerSeries.constantCoeff p) + (MvPowerSeries.X 0 * s 0 +
      MvPowerSeries.X 1 * s 1 + MvPowerSeries.X 2 * s 2) := by rw [← hs]; ring
  have h2 : jet v (MvPowerSeries.C (MvPowerSeries.constantCoeff p)) =
      PowerSeries.C (MvPowerSeries.constantCoeff p) := (jet v).commutes _
  conv_lhs => rw [h1]
  simp [h2, jet_X]

/-- The linear part of a series without constant term, seen on lines. -/
lemma exists_linear_part {x : Ser k} (hx : x ∈ mm k) : ∃ l : Fin 3 → k, ∀ v, ∃ y : PowerSeries k,
    jet v x = PowerSeries.X * y ∧ PowerSeries.constantCoeff y = l ⬝ᵥ v := by
  obtain ⟨s, rfl⟩ := exists_eq_sum_X (mem_mm_iff.mp hx)
  refine ⟨fun j => MvPowerSeries.constantCoeff (s j), fun v =>
    ⟨PowerSeries.C (v 0) * jet v (s 0) + PowerSeries.C (v 1) * jet v (s 1) +
      PowerSeries.C (v 2) * jet v (s 2), ?_, ?_⟩⟩
  · simp only [map_add, map_mul, jet_X]; ring
  · simp only [map_add, map_mul, constantCoeff_jet, PowerSeries.constantCoeff_C, dotProduct,
      Fin.sum_univ_three]
    ring

lemma aeval_line {σ : Type*} {p : MvPolynomial σ k} {n : ℕ} (hp : p.IsHomogeneous n) (w : σ → k) :
    aeval (fun j => (PowerSeries.X * PowerSeries.C (w j) : PowerSeries k)) p =
      PowerSeries.X ^ n * PowerSeries.C (eval w p) := by
  rw [aeval_def, eval₂_eq, eval_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ i ∈ m.support, m i = n := by
    by_contra h
    exact mem_support_iff.mp hm (hp.coeff_eq_zero (by rwa [Finsupp.degree_apply]))
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, map_mul, map_prod,
    map_pow]
  change PowerSeries.C _ * _ = _
  ring

/-- The local equation of a chart on lines, computed from the form `w Q + c`. The vectors `W v` are
the first three coordinates of the direction of the line. -/
lemma jet_localEq {f : CubicForm k} {M M₀ : Matrix (Fin 4) (Fin 4) k} (hM : M.det ≠ 0)
    (hM₀ : M₀.det ≠ 0) (h3 : M 3 = M₀ 3) {Q c : MvPolynomial (Fin 3) k}
    (h : IsCone (subst M₀ f.1) Q c) :
    ∃ W : Matrix (Fin 3) (Fin 3) k, W.det ≠ 0 ∧ ∀ v, ∃ r : k,
      jet v (localEq M f) = PowerSeries.X ^ 2 * (PowerSeries.C (eval (W *ᵥ v) Q) +
        PowerSeries.X * PowerSeries.C (r * eval (W *ᵥ v) Q + eval (W *ᵥ v) c)) := by
  have hu₀ : IsUnit M₀.det := isUnit_iff_ne_zero.mpr hM₀
  let N := M * M₀⁻¹
  have hN : N.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero hM (inv_ne_zero hM₀)
  have hMN : subst M f.1 = subst N (subst M₀ f.1) := by
    rw [← AlgHom.comp_apply, ← subst_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₀,
      Matrix.mul_one]
  have hN3 : N 3 = e3 := by
    have : N 3 = M 3 ᵥ* M₀⁻¹ := by
      funext j; simp [N, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [this, h3, show M₀ 3 = e3 ᵥ* M₀ from (Matrix.single_one_vecMul _ _).symm,
      Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu₀, Matrix.vecMul_one]
  have hN30 : N 3 0 = 0 := by rw [hN3]; simp
  have hN31 : N 3 1 = 0 := by rw [hN3]; simp
  have hN32 : N 3 2 = 0 := by rw [hN3]; simp
  have hN33 : N 3 3 = 1 := by rw [hN3]; simp
  let W : Matrix (Fin 3) (Fin 3) k := Matrix.of fun j i => N i.castSucc j.castSucc
  refine ⟨W, ?_, fun v => ⟨∑ i : Fin 3, v i * N i.castSucc 3, ?_⟩⟩
  · intro h0
    obtain ⟨v, hv, hWv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hcol : ∀ j, v 0 * N 0 (Fin.castSucc j) + v 1 * N 1 (Fin.castSucc j) +
        v 2 * N 2 (Fin.castSucc j) = 0 := by
      intro j
      have := congrFun hWv j
      simp only [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Pi.zero_apply] at this
      rw [← this]
      change _ = N 0 (Fin.castSucc j) * v 0 + N 1 (Fin.castSucc j) * v 1 + N 2 (Fin.castSucc j) * v 2
      ring
    let r := v 0 * N 0 3 + v 1 * N 1 3 + v 2 * N 2 3
    have h1 : ![v 0, v 1, v 2, -r] ᵥ* N = 0 := by
      funext j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply]
      fin_cases j
      · have := hcol 0; simp only [Fin.castSucc_zero] at this
        simp only [Fin.zero_eta, hN30]; linear_combination this
      · have := hcol 1; simp only [Fin.castSucc_one] at this
        simp only [Fin.mk_one, hN31]; linear_combination this
      · have := hcol 2
        change v 0 * N 0 2 + v 1 * N 1 2 + v 2 * N 2 2 = 0 at this
        change v 0 * N 0 2 + v 1 * N 1 2 + v 2 * N 2 2 + -r * N 3 2 = 0
        rw [hN32]; linear_combination this
      · change v 0 * N 0 3 + v 1 * N 1 3 + v 2 * N 2 3 + -r * N 3 3 = 0
        rw [hN33]; simp only [r]; ring
    have h2 := Matrix.eq_zero_of_vecMul_eq_zero hN h1
    apply hv
    funext i
    fin_cases i
    · exact congrFun h2 0
    · exact congrFun h2 1
    · exact congrFun h2 2
  · let ζ : Fin 4 → PowerSeries k := ![PowerSeries.X * PowerSeries.C (v 0),
      PowerSeries.X * PowerSeries.C (v 1), PowerSeries.X * PowerSeries.C (v 2), 1]
    let z : Fin 4 → PowerSeries k := fun j => ∑ i, PowerSeries.C (N i j) * ζ i
    have hcomp : ((aeval (fun j => (PowerSeries.X * PowerSeries.C (v j) : PowerSeries k))).comp
        ((aeval ![X 0, X 1, X 2, (1 : MvPolynomial (Fin 3) k)]).comp (subst N))) = aeval z := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, subst_X, map_sum, map_mul, aeval_X, z]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hC : ∀ r : k, aeval (fun j => (PowerSeries.X * PowerSeries.C (v j) : PowerSeries k))
          (aeval ![X 0, X 1, X 2, (1 : MvPolynomial (Fin 3) k)] (C r)) = PowerSeries.C r := by
        intro r; rw [algHom_C, algebraMap_eq, algHom_C]; rfl
      rw [hC]
      congr 1
      fin_cases i <;> simp [ζ]
    have hz3 : z 3 = 1 + PowerSeries.X * PowerSeries.C (∑ i : Fin 3, v i * N i.castSucc 3) := by
      simp only [z, ζ, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.cons_val, hN33, map_add,
        map_mul, map_one]
      change _ = 1 + PowerSeries.X * (PowerSeries.C (v 0) * PowerSeries.C (N 0 3) +
        PowerSeries.C (v 1) * PowerSeries.C (N 1 3) + PowerSeries.C (v 2) * PowerSeries.C (N 2 3))
      ring
    have hzj : z ∘ Fin.castSucc = fun j => PowerSeries.X * PowerSeries.C ((W *ᵥ v) j) := by
      funext j
      have hj : N 3 (Fin.castSucc j) = 0 := by fin_cases j <;> assumption
      simp only [Function.comp_apply, z, ζ, Fin.sum_univ_four, Matrix.cons_val, hj, W,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, map_add, map_mul, map_zero]
      change _ = PowerSeries.X * (PowerSeries.C (N 0 (Fin.castSucc j)) * PowerSeries.C (v 0) +
        PowerSeries.C (N 1 (Fin.castSucc j)) * PowerSeries.C (v 1) +
        PowerSeries.C (N 2 (Fin.castSucc j)) * PowerSeries.C (v 2))
      ring
    rw [localEq, hMN, jet_coe]
    have e := DFunLike.congr_fun hcomp (subst M₀ f.1)
    simp only [AlgHom.comp_apply] at e
    rw [e, h.eq, map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hzj, aeval_line h.hQ,
      aeval_line h.hc, hz3]
    simp only [map_add, map_mul]
    ring

/-! ### Comparison of two local rings -/

/-- An isomorphism `k[[X,Y,Z]]/(g) ≅ k[[X,Y,Z]]/(g')` sends the variables to coordinates. -/
lemma exists_coords {g g' : Ser k} (hg : g ∈ mm k)
    (e : (Ser k ⧸ Ideal.span {g}) ≃ₐ[k] (Ser k ⧸ Ideal.span {g'})) (j : Fin 3) :
    ∃ y ∈ mm k, e (Ideal.Quotient.mk _ (MvPowerSeries.X j)) = Ideal.Quotient.mk _ y := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk _ (MvPowerSeries.X j)))
  refine ⟨y, ?_, hy.symm⟩
  rw [mem_mm_iff]
  by_contra h0
  have hu : IsUnit y := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
  have h1 : IsUnit (e (Ideal.Quotient.mk _ (MvPowerSeries.X j))) := by
    rw [← hy]; exact hu.map _
  have h2 : IsUnit (Ideal.Quotient.mk (Ideal.span {g}) (MvPowerSeries.X j : Ser k)) :=
    (MulEquiv.isUnit_map e).mp h1
  obtain ⟨b, hb⟩ := h2.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hb
  have h3 : (MvPowerSeries.X j * b - 1 : Ser k) ∈ mm k :=
    (Ideal.span_le.mpr (by simpa using hg)) hb
  have h4 := mem_mm_iff.mp h3
  simp at h4

/-- **Comparison of quadratic parts** (blueprint M4.7). If `p` is of type `A_n`, the quadratic
part of `XY + Z^(n+1)` is a nonzero multiple of `Q` up to linear isomorphisms `Λ`, `W`; the last
clause is the additional relation in degree three. -/
theorem exists_comparison {n : ℕ} (hn : 1 ≤ n) {f : CubicForm k} {M₀ : Matrix (Fin 4) (Fin 4) k}
    (hM₀ : M₀.det ≠ 0) {Q c : MvPolynomial (Fin 3) k} (h : IsCone (subst M₀ f.1) Q c)
    (hA : IsTypeA n f (M₀ 3)) :
    ∃ (Λ W : Matrix (Fin 3) (Fin 3) k) (u₀ : k), Λ.det ≠ 0 ∧ W.det ≠ 0 ∧ ∀ v,
      ((Λ *ᵥ v) 0 * (Λ *ᵥ v) 1 + (if n = 1 then (Λ *ᵥ v) 2 ^ 2 else 0) = u₀ * eval (W *ᵥ v) Q) ∧
      (n = 2 → eval (W *ᵥ v) Q = 0 → eval (W *ᵥ v) c = 0 → (Λ *ᵥ v) 0 = 0 → (Λ *ᵥ v) 1 = 0 →
        (Λ *ᵥ v) 2 = 0) := by
  obtain ⟨M, hM, hM3, ⟨e⟩⟩ := hA
  obtain ⟨W, hW, hjet⟩ := jet_localEq (isUnit_iff_ne_zero.mp hM) hM₀ hM3 h
  set g := localEq M f with hgdef
  set g' : Ser k := MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 2 ^ (n + 1) with hg'def
  have hg : g ∈ mm k := by
    obtain ⟨r, hr⟩ := hjet 0
    rw [mem_mm_iff, ← constantCoeff_jet 0, hr]; simp
  have hg' : g' ∈ mm k := by rw [mem_mm_iff]; simp [hg'def]
  choose x hx hex using exists_coords hg' e.symm
  choose y hy hey using exists_coords hg e
  choose l hl using fun i => exists_linear_part (hx i)
  let Λ : Matrix (Fin 3) (Fin 3) k := Matrix.of l
  -- the relation
  have hrel : ∃ u, x 0 * x 1 + x 2 ^ (n + 1) = g * u := by
    have h0 : Ideal.Quotient.mk (Ideal.span {g'}) g' = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g')
    have h1 : e.symm (Ideal.Quotient.mk _ (MvPowerSeries.X 0 * MvPowerSeries.X 1 +
        MvPowerSeries.X 2 ^ (n + 1))) = 0 := by
      rw [← hg'def, h0, map_zero]
    simp only [map_add, map_mul, map_pow] at h1
    rw [hex, hex, hex, ← map_mul, ← map_pow, ← map_add, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h1
    exact h1
  obtain ⟨u, hu⟩ := hrel
  -- the linear parts are independent
  have hΛ : Λ.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hΛv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv
    funext j
    obtain ⟨s, hs⟩ := exists_eq_sum_X (mem_mm_iff.mp (hy j))
    choose s' hs' using fun i => Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ (s i)))
    have h1 : Ideal.Quotient.mk (Ideal.span {g}) (MvPowerSeries.X j) =
        Ideal.Quotient.mk _ (x 0 * s' 0 + x 1 * s' 1 + x 2 * s' 2) := by
      rw [← e.symm_apply_apply (Ideal.Quotient.mk _ (MvPowerSeries.X j)), hey, hs]
      simp only [map_add, map_mul, hex, hs']
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
    obtain ⟨t, ht⟩ := h1
    have h2 := congrArg (jet v) ht
    obtain ⟨r, hr⟩ := hjet v
    choose y' hy' hy0 using fun i => hl i v
    simp only [map_sub, map_add, map_mul, jet_X, hr, hy'] at h2
    have h3 : PowerSeries.X * (PowerSeries.C (v j)) = PowerSeries.X * (y' 0 * jet v (s' 0) +
        y' 1 * jet v (s' 1) + y' 2 * jet v (s' 2) + PowerSeries.X * ((PowerSeries.C (eval (W *ᵥ v) Q)
          + PowerSeries.X * PowerSeries.C (r * eval (W *ᵥ v) Q + eval (W *ᵥ v) c)) * jet v t)) := by
      simp only [map_add, map_mul]
      linear_combination h2
    have h4 := congrArg PowerSeries.constantCoeff (mul_left_cancel₀ PowerSeries.X_ne_zero h3)
    have h5 : ∀ i, PowerSeries.constantCoeff (y' i) = 0 := fun i => by
      rw [hy0]; exact congrFun hΛv i
    simpa [h5] using h4
  refine ⟨Λ, W, MvPowerSeries.constantCoeff u, hΛ, hW, fun v => ?_⟩
  obtain ⟨r, hr⟩ := hjet v
  choose y' hy' hy0 using fun i => hl i v
  have hy0' : ∀ i, PowerSeries.constantCoeff (y' i) = (Λ *ᵥ v) i := hy0
  have h2 := congrArg (jet v) hu
  simp only [map_add, map_mul, map_pow, hr, hy'] at h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h3 : PowerSeries.X ^ 2 * (y' 0 * y' 1 + PowerSeries.X ^ m * y' 2 ^ (m + 2)) =
      PowerSeries.X ^ 2 * ((PowerSeries.C (eval (W *ᵥ v) Q) + PowerSeries.X *
        PowerSeries.C (r * eval (W *ᵥ v) Q + eval (W *ᵥ v) c)) * jet v u) := by
    simp only [map_add, map_mul]
    linear_combination h2
  have h4 := mul_left_cancel₀ (pow_ne_zero 2 PowerSeries.X_ne_zero) h3
  constructor
  · have h5 := congrArg PowerSeries.constantCoeff h4
    simp only [map_add, map_mul, map_pow, hy0', constantCoeff_jet, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_mul, add_zero] at h5
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h5 ⊢; linear_combination h5
    · rw [zero_pow hm.ne', zero_mul, add_zero] at h5
      rw [ite_eq_right (by omega)]; linear_combination h5
  · intro hm hQ0 hc0 h00 h01
    obtain rfl : m = 1 := by omega
    rw [hQ0, hc0] at h4
    have hd : ∀ i, (Λ *ᵥ v) i = 0 → ∃ q, y' i = PowerSeries.X * q := fun i hi =>
      PowerSeries.X_dvd_iff.mpr (by rw [hy0', hi])
    obtain ⟨q0, hq0⟩ := hd 0 h00
    obtain ⟨q1, hq1⟩ := hd 1 h01
    have h5 : PowerSeries.X * (PowerSeries.X * (q0 * q1) + y' 2 ^ 3) = PowerSeries.X * 0 := by
      rw [hq0, hq1] at h4
      simp only [mul_zero, zero_add, map_zero, zero_mul] at h4 ⊢
      linear_combination h4
    have h6 := congrArg PowerSeries.constantCoeff (mul_left_cancel₀ PowerSeries.X_ne_zero h5)
    simp only [map_add, map_mul, map_pow, hy0', PowerSeries.constantCoeff_X, zero_mul, zero_add,
      map_zero] at h6
    exact pow_eq_zero_iff three_ne_zero |>.mp h6

/-! ### Consequences -/

lemma exists_preimage {A : Matrix (Fin 3) (Fin 3) k} (hA : A.det ≠ 0) (z : Fin 3 → k) :
    ∃ v, A *ᵥ v = z :=
  ⟨A⁻¹ *ᵥ z, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec]⟩

/-- If `Q` does not involve `Z`, the point is not of type `A₁`. -/
theorem not_isTypeA_one [CharZero k] {f : CubicForm k} {M : Matrix (Fin 4) (Fin 4) k}
    (hM : M.det ≠ 0) {Q c : MvPolynomial (Fin 3) k} (h : IsCone (subst M f.1) Q c)
    {a : Fin 3 → k} (ha : a ≠ 0) (hQ : ∀ v, eval (v + a) Q = eval v Q) : ¬ IsTypeA 1 f (M 3) := by
  intro hA
  obtain ⟨Λ, W, u₀, hΛ, hW, H⟩ := exists_comparison le_rfl hM h hA
  obtain ⟨b, hb⟩ := exists_preimage hW a
  have key : ∀ z : Fin 3 → k, (z 0 + (Λ *ᵥ b) 0) * (z 1 + (Λ *ᵥ b) 1) + (z 2 + (Λ *ᵥ b) 2) ^ 2 =
      z 0 * z 1 + z 2 ^ 2 := by
    intro z
    obtain ⟨v, hv⟩ := exists_preimage hΛ z
    have h1 := (H (v + b)).1
    have h2 := (H v).1
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hv, hb, hQ] at h1
    rw [hv] at h2
    simp only [ite_true, Pi.add_apply] at h1 h2
    rw [h1, h2]
  have k0 := key ![0, 0, 0]
  have k1 := key ![1, 0, 0]
  have k2 := key ![0, 1, 0]
  have k3 := key ![0, 0, 1]
  simp only [Matrix.cons_val] at k0 k1 k2 k3
  have e1 : (Λ *ᵥ b) 1 = 0 := by linear_combination k1 - k0
  have e0 : (Λ *ᵥ b) 0 = 0 := by linear_combination k2 - k0
  have e2 : (Λ *ᵥ b) 2 = 0 := by
    have : (2 : k) * (Λ *ᵥ b) 2 = 0 := by linear_combination k3 - k0
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hb0 : b = 0 := Matrix.eq_zero_of_mulVec_eq_zero hΛ (by funext i; fin_cases i <;> assumption)
  rw [hb0, Matrix.mulVec_zero] at hb
  exact ha hb.symm

/-- A translation that preserves the quadratic part is, in the coordinates of type `A_n`, `n ≥ 2`,
a multiple of the last unit vector. -/
lemma vertex_of_translation {n : ℕ} (hn : 2 ≤ n) {Λ W : Matrix (Fin 3) (Fin 3) k} {u₀ : k}
    {Q : MvPolynomial (Fin 3) k} (hΛ : Λ.det ≠ 0)
    (H : ∀ v, (Λ *ᵥ v) 0 * (Λ *ᵥ v) 1 + (if n = 1 then (Λ *ᵥ v) 2 ^ 2 else 0) =
      u₀ * eval (W *ᵥ v) Q)
    {b : Fin 3 → k} (hQ : ∀ v, eval (v + W *ᵥ b) Q = eval v Q) :
    (Λ *ᵥ b) 0 = 0 ∧ (Λ *ᵥ b) 1 = 0 := by
  have hn1 : n ≠ 1 := by omega
  simp only [hn1, ite_false, add_zero] at H
  have key : ∀ z : Fin 3 → k, (z 0 + (Λ *ᵥ b) 0) * (z 1 + (Λ *ᵥ b) 1) = z 0 * z 1 := by
    intro z
    obtain ⟨v, hv⟩ := exists_preimage hΛ z
    have h1 := H (v + b)
    have h2 := H v
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hv, hQ] at h1
    rw [hv] at h2
    simp only [Pi.add_apply] at h1
    rw [h1, h2]
  have k0 := key ![0, 0, 0]
  have k1 := key ![1, 0, 0]
  have k2 := key ![0, 1, 0]
  simp only [Matrix.cons_val] at k0 k1 k2
  exact ⟨by linear_combination k2 - k0, by linear_combination k1 - k0⟩

/-- If `Q = aX²`, the point is not of type `A_n` for any `n ≥ 1`. -/
theorem not_isTypeA_of_rank_one [CharZero k] {n : ℕ} (hn : 1 ≤ n) {f : CubicForm k}
    {M : Matrix (Fin 4) (Fin 4) k} (hM : M.det ≠ 0) {a : k} {c : MvPolynomial (Fin 3) k}
    (h : IsCone (subst M f.1) (C a * X 0 ^ 2) c) : ¬ IsTypeA n f (M 3) := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    exact not_isTypeA_one hM h (a := ![0, 0, 1]) (fun h0 => one_ne_zero (congrFun h0 2))
      (fun v => by simp [Matrix.vecHead, Matrix.vecTail])
  intro hA
  obtain ⟨Λ, W, u₀, hΛ, hW, H⟩ := exists_comparison hn hM h hA
  obtain ⟨b, hb⟩ := exists_preimage hW ![0, 1, 0]
  obtain ⟨b', hb'⟩ := exists_preimage hW ![0, 0, 1]
  obtain ⟨p0, p1⟩ := vertex_of_translation h2 hΛ (fun v => (H v).1) (b := b)
    (fun v => by rw [hb]; simp [Matrix.vecHead, Matrix.vecTail])
  obtain ⟨q0, q1⟩ := vertex_of_translation h2 hΛ (fun v => (H v).1) (b := b')
    (fun v => by rw [hb']; simp [Matrix.vecHead, Matrix.vecTail])
  -- `Λ b` and `Λ b'` are proportional
  have h3 : (Λ *ᵥ b') 2 • b - (Λ *ᵥ b) 2 • b' = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hΛ
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    funext i
    fin_cases i
    · simp [p0, q0]
    · simp [p1, q1]
    · simp [mul_comm]
  have h4 := congrArg (W *ᵥ ·) h3
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hb, hb', Matrix.mulVec_zero] at h4
  have h5 : (Λ *ᵥ b') 2 = 0 := by simpa using congrFun h4 1
  have hb0 : b' = 0 := Matrix.eq_zero_of_mulVec_eq_zero hΛ
    (by funext i; fin_cases i <;> assumption)
  rw [hb0, Matrix.mulVec_zero] at hb'
  exact one_ne_zero (congrFun hb' 2).symm

/-- If `Q = XY` and `c` has no `Z³` term, the point is not of type `A₂` (article, Cor. `A2`). -/
theorem not_isTypeA_two {f : CubicForm k} {M : Matrix (Fin 4) (Fin 4) k} (hM : M.det ≠ 0)
    {c : MvPolynomial (Fin 3) k} (h : IsCone (subst M f.1) (X 0 * X 1) c)
    (hc : eval ![0, 0, 1] c = 0) : ¬ IsTypeA 2 f (M 3) := by
  intro hA
  obtain ⟨Λ, W, u₀, hΛ, hW, H⟩ := exists_comparison one_le_two hM h hA
  obtain ⟨b, hb⟩ := exists_preimage hW ![0, 0, 1]
  obtain ⟨p0, p1⟩ := vertex_of_translation le_rfl hΛ (fun v => (H v).1) (b := b)
    (fun v => by rw [hb]; simp [Matrix.vecHead, Matrix.vecTail])
  have p2 := (H b).2 rfl (by rw [hb]; simp) (by rw [hb]; exact hc) p0 p1
  have hb0 : b = 0 := Matrix.eq_zero_of_mulVec_eq_zero hΛ
    (by funext i; fin_cases i <;> assumption)
  rw [hb0, Matrix.mulVec_zero] at hb
  exact one_ne_zero (congrFun hb 2).symm

/-- If `Q = XY + Z²`, the point is not of type `A_n` for `n ≥ 2`. -/
theorem not_isTypeA_of_rank_three [CharZero k] {n : ℕ} (hn : 2 ≤ n) {f : CubicForm k}
    {M : Matrix (Fin 4) (Fin 4) k} (hM : M.det ≠ 0) {c : MvPolynomial (Fin 3) k}
    (h : IsCone (subst M f.1) (X 0 * X 1 + X 2 ^ 2) c) : ¬ IsTypeA n f (M 3) := by
  intro hA
  obtain ⟨Λ, W, u₀, hΛ, hW, H⟩ := exists_comparison (by omega) hM h hA
  have hn1 : n ≠ 1 := by omega
  have H' : ∀ v, (Λ *ᵥ v) 0 * (Λ *ᵥ v) 1 =
      u₀ * ((W *ᵥ v) 0 * (W *ᵥ v) 1 + (W *ᵥ v) 2 ^ 2) := fun v => by
    have := (H v).1
    rw [ite_eq_right hn1, add_zero] at this
    rw [this]; simp
  have hu : u₀ ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := exists_preimage hΛ ![1, 1, 0]
    have := H' v
    rw [hv] at this; simp at this
  obtain ⟨b, hb⟩ := exists_preimage hΛ ![0, 0, 1]
  -- translation by `W b` preserves `XY + Z²`
  have key : ∀ z : Fin 3 → k, (z 0 + (W *ᵥ b) 0) * (z 1 + (W *ᵥ b) 1) + (z 2 + (W *ᵥ b) 2) ^ 2 =
      z 0 * z 1 + z 2 ^ 2 := by
    intro z
    obtain ⟨v, hv⟩ := exists_preimage hW z
    have h1 := H' (v + b)
    have h2 := H' v
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hv, hb] at h1
    rw [hv] at h2
    simp only [Pi.add_apply, Matrix.cons_val, add_zero] at h1
    exact mul_left_cancel₀ hu (by rw [← h1, ← h2])
  have k0 := key ![0, 0, 0]
  have k1 := key ![1, 0, 0]
  have k2 := key ![0, 1, 0]
  have k3 := key ![0, 0, 1]
  simp only [Matrix.cons_val] at k0 k1 k2 k3
  have e1 : (W *ᵥ b) 1 = 0 := by linear_combination k1 - k0
  have e0 : (W *ᵥ b) 0 = 0 := by linear_combination k2 - k0
  have e2 : (W *ᵥ b) 2 = 0 := by
    have : (2 : k) * (W *ᵥ b) 2 = 0 := by linear_combination k3 - k0
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hb0 : b = 0 := Matrix.eq_zero_of_mulVec_eq_zero hW (by funext i; fin_cases i <;> assumption)
  rw [hb0, Matrix.mulVec_zero] at hb
  exact one_ne_zero (congrFun hb 2).symm

/-- **`A₁` and `A₂` exclude each other** (blueprint M4.9). -/
theorem not_isTypeA_two_of_one [IsAlgClosed k] [CharZero k] {f : CubicForm k} {p : Fin 4 → k}
    (hs : SingularAt f p) (h1 : IsTypeA 1 f p) : ¬ IsTypeA 2 f p := by
  obtain ⟨M, hM, rfl, Q, c, hc, rfl | rfl | ⟨a, rfl⟩⟩ := hs.exists_chart
  · exact not_isTypeA_of_rank_three le_rfl hM hc
  · exact absurd h1 (not_isTypeA_one hM hc (a := ![0, 0, 1])
      (fun h0 => one_ne_zero (congrFun h0 2)) (fun v => by simp [Matrix.vecHead, Matrix.vecTail]))
  · exact absurd h1 (not_isTypeA_of_rank_one le_rfl hM hc)

end CubicGIT
