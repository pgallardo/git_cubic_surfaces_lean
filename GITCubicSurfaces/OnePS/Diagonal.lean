import GITCubicSurfaces.Orbit

/-!
# One-parameter subgroups of `SL₄` are diagonalizable

Blueprint item M2.1. The article states this at the start of the proof of Cor. `hmsupp`.
No project axiom is used.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

lemma infinite_ne_zero [Infinite k] : {x : k | x ≠ 0}.Infinite :=
  (Set.finite_singleton (0 : k)).infinite_compl

/-- Two polynomials that agree on `kˣ` are equal. -/
lemma poly_eq_of_units [Infinite k] {p q : Polynomial k}
    (h : ∀ t : kˣ, p.eval (t : k) = q.eval (t : k)) : p = q :=
  Polynomial.eq_of_infinite_eval_eq _ _
    (infinite_ne_zero.mono fun x hx => h (Units.mk0 x hx))

/-- The diagonal matrix `diag(t^{r₀}, …, t^{r₃})`. -/
def diagMat (r : Fin 4 → ℤ) (t : kˣ) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.diagonal fun i => ((t ^ r i : kˣ) : k)

lemma det_diagMat (r : Fin 4 → ℤ) (t : kˣ) :
    (diagMat r t).det = ((t ^ (∑ i, r i) : kˣ) : k) := by
  rw [diagMat, Matrix.det_diagonal, ← Units.coe_prod]
  congr 1
  simp [Fin.prod_univ_four, Fin.sum_univ_four, _root_.zpow_add]

/-- The diagonal one-parameter subgroup with weights `r`. -/
def diagPS (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0) : OnePS k where
  toHom :=
    { toFun := fun t => ⟨diagMat r t, by rw [det_diagMat, hr]; simp⟩
      map_one' := by
        apply Subtype.ext
        simp [diagMat]
      map_mul' := fun s t => by
        apply Subtype.ext
        change diagMat r (s * t) = diagMat r s * diagMat r t
        simp [diagMat, Matrix.diagonal_mul_diagonal, mul_zpow] }
  regular := fun i j => by
    change ∃ (n : ℕ) (p : Polynomial k), ∀ t : kˣ, (t : k) ^ n * diagMat r t i j = p.eval (t : k)
    by_cases hij : i = j
    · subst hij
      refine ⟨(-r i).toNat, Polynomial.X ^ (r i).toNat, fun t => ?_⟩
      simp only [diagMat, Matrix.diagonal_apply_eq, Polynomial.eval_pow, Polynomial.eval_X]
      have : t ^ (-r i).toNat * t ^ r i = t ^ (r i).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_add]
        congr 1; omega
      exact_mod_cast congrArg Units.val this
    · exact ⟨0, 0, fun t => by simp [diagMat, hij]⟩

lemma coe_diagPS (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0) (t : kˣ) :
    ((diagPS r hr).toHom t : Matrix (Fin 4) (Fin 4) k) = diagMat r t := rfl

/-- Expansion of a one-parameter subgroup: `t^N ρ(t) = ∑ t^m B_m`. -/
lemma OnePS.exists_expansion (ρ : OnePS k) :
    ∃ (N M : ℕ) (B : ℕ → Matrix (Fin 4) (Fin 4) k), ∀ t : kˣ,
      (t : k) ^ N • (ρ.toHom t : Matrix (Fin 4) (Fin 4) k) =
        ∑ m ∈ Finset.range M, (t : k) ^ m • B m := by
  choose n p hp using ρ.regular
  let N := ∑ i, ∑ j, n i j
  have hN : ∀ i j, n i j ≤ N := fun i j =>
    (Finset.single_le_sum (f := fun j => n i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, n i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  let q : Fin 4 → Fin 4 → Polynomial k := fun i j => Polynomial.X ^ (N - n i j) * p i j
  let M := (∑ i, ∑ j, (q i j).natDegree) + 1
  have hM : ∀ i j, (q i j).natDegree < M := fun i j => Nat.lt_succ_of_le <|
    (Finset.single_le_sum (f := fun j => (q i j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (q i j).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  refine ⟨N, M, fun m => Matrix.of fun i j => (q i j).coeff m, fun t => ?_⟩
  ext i j
  have h1 : (t : k) ^ N * (ρ.toHom t : Matrix (Fin 4) (Fin 4) k) i j = (q i j).eval (t : k) := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp i j t]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hN i j)]
  rw [Matrix.smul_apply, smul_eq_mul, h1, Polynomial.eval_eq_sum_range' (hM i j), Matrix.sum_apply]
  exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]

/-- Matrix-valued polynomials that agree on `kˣ` have the same coefficients. -/
lemma matrix_coeff_eq [Infinite k] {M : ℕ} {A B : ℕ → Matrix (Fin 4) (Fin 4) k}
    (h : ∀ t : kˣ, ∑ m ∈ Finset.range M, (t : k) ^ m • A m =
      ∑ m ∈ Finset.range M, (t : k) ^ m • B m) {m : ℕ} (hm : m < M) : A m = B m := by
  ext i j
  let P : (ℕ → Matrix (Fin 4) (Fin 4) k) → Polynomial k := fun A =>
    ∑ m ∈ Finset.range M, Polynomial.C (A m i j) * Polynomial.X ^ m
  have hP : ∀ (A : ℕ → Matrix (Fin 4) (Fin 4) k) (t : k),
      (P A).eval t = (∑ m ∈ Finset.range M, t ^ m • A m) i j := fun A t => by
    simp only [P, Polynomial.eval_finsetSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hc : ∀ A : ℕ → Matrix (Fin 4) (Fin 4) k, (P A).coeff m = A m i j := fun A => by
    simp [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hm]
  rw [← hc A, ← hc B, poly_eq_of_units (p := P A) (q := P B) fun t => by rw [hP, hP, h t]]

lemma eq_zero_of_zpow_eq_one [Infinite k] {n : ℤ} (h : ∀ t : kˣ, t ^ n = 1) : n = 0 := by
  by_contra hn
  have hn' : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have h' : ∀ t : kˣ, t ^ n.natAbs = 1 := fun t => by
    rcases Int.natAbs_eq n with h1 | h1
    · rw [← zpow_natCast, ← h1, h t]
    · have := h t
      rw [h1, _root_.zpow_neg, inv_eq_one, zpow_natCast] at this
      exact this
  have hp : (Polynomial.X ^ n.natAbs : Polynomial k) = Polynomial.C 1 := poly_eq_of_units fun t => by
    simpa using congrArg Units.val (h' t)
  have := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at this
  omega

/-- The coefficient matrices of a one-parameter subgroup are orthogonal idempotents with sum `1`. -/
lemma OnePS.exists_idempotents [Infinite k] (ρ : OnePS k) :
    ∃ (N M : ℕ) (B : ℕ → Matrix (Fin 4) (Fin 4) k),
      (∀ t : kˣ, (t : k) ^ N • (ρ.toHom t : Matrix (Fin 4) (Fin 4) k) =
        ∑ m ∈ Finset.range M, (t : k) ^ m • B m) ∧
      (∀ m < M, ∀ l < M, B m * B l = if m = l then B m else 0) ∧
      ∑ m ∈ Finset.range M, B m = 1 := by
  obtain ⟨N, M, B, h⟩ := ρ.exists_expansion
  refine ⟨N, M, B, h, fun m hm l hl => ?_, ?_⟩
  · have h1 : ∀ t : kˣ, B m * ∑ l ∈ Finset.range M, (t : k) ^ l • B l = (t : k) ^ m • B m := by
      intro t
      refine matrix_coeff_eq (M := M)
        (A := fun m => B m * ∑ l ∈ Finset.range M, (t : k) ^ l • B l)
        (B := fun m => (t : k) ^ m • B m) (fun s => ?_) hm
      have e1 : ∑ m ∈ Finset.range M, (s : k) ^ m • (B m * ∑ l ∈ Finset.range M, (t : k) ^ l • B l)
          = (∑ m ∈ Finset.range M, (s : k) ^ m • B m) * ∑ l ∈ Finset.range M, (t : k) ^ l • B l := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Matrix.smul_mul _ _ _).symm
      rw [e1, ← h s, ← h t]
      have e2 : ∑ m ∈ Finset.range M, (s : k) ^ m • (t : k) ^ m • B m =
          ∑ m ∈ Finset.range M, ((s * t : kˣ) : k) ^ m • B m :=
        Finset.sum_congr rfl fun _ _ => by rw [smul_smul, Units.val_mul, mul_pow]
      rw [e2, ← h (s * t), map_mul, Matrix.SpecialLinearGroup.coe_mul, Units.val_mul, mul_pow,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine matrix_coeff_eq (M := M) (A := fun l => B m * B l)
      (B := fun l => if m = l then B m else 0) (fun t => ?_) hl
    have e3 : ∑ l ∈ Finset.range M, (t : k) ^ l • (B m * B l) =
        B m * ∑ l ∈ Finset.range M, (t : k) ^ l • B l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Matrix.mul_smul _ _ _).symm
    rw [e3, h1 t]
    simp [hm]
  · have := h 1
    simpa using this.symm

/-- **Diagonalization.** Every one-parameter subgroup of `SL₄` is conjugate to `diag(t^r)` with
decreasing weights `r` of sum `0`. -/
theorem OnePS.exists_diagonal [Infinite k] (ρ : OnePS k) :
    ∃ (g : SL(4, k)) (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0), Antitone r ∧
      ∀ t, g * ρ.toHom t * g⁻¹ = (diagPS r hr).toHom t := by
  obtain ⟨N, M, B, hB, hmul, hone⟩ := ρ.exists_idempotents
  let S : Set (Fin 4 → k) := {v | ∃ m < M, B m *ᵥ v = v}
  have hS : Submodule.span k S = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ?_
    have hv : v = ∑ m ∈ Finset.range M, B m *ᵥ v := by
      rw [← Matrix.sum_mulVec, hone, Matrix.one_mulVec]
    rw [hv]
    refine Submodule.sum_mem _ fun m hm => Submodule.subset_span ⟨m, Finset.mem_range.mp hm, ?_⟩
    rw [Matrix.mulVec_mulVec, hmul m (Finset.mem_range.mp hm) m (Finset.mem_range.mp hm), ite_eq_left rfl]
  have hact : ∀ v, ∀ m < M, B m *ᵥ v = v → ∀ t : kˣ,
      (ρ.toHom t : Matrix (Fin 4) (Fin 4) k) *ᵥ v = ((t ^ ((m : ℤ) - N) : kˣ) : k) • v := by
    intro v m hm hv t
    have h1 : (t : k) ^ N • ((ρ.toHom t : Matrix (Fin 4) (Fin 4) k) *ᵥ v) = (t : k) ^ m • v := by
      rw [← Matrix.smul_mulVec, hB t, Matrix.sum_mulVec, Finset.sum_eq_single m]
      · rw [Matrix.smul_mulVec, hv]
      · intro l hl hlm
        rw [Matrix.smul_mulVec, ← hv, Matrix.mulVec_mulVec, hmul l (Finset.mem_range.mp hl) m hm,
          ite_eq_right hlm, Matrix.zero_mulVec, smul_zero]
      · exact fun h => absurd (Finset.mem_range.mpr hm) h
    have h2 : ((t ^ ((m : ℤ) - N) : kˣ) : k) = ((t : k) ^ N)⁻¹ * (t : k) ^ m := by
      rw [_root_.zpow_sub, zpow_natCast, zpow_natCast]
      simp [mul_comm]
    rw [h2, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero N t.ne_zero), one_smul]
  -- a basis of weight vectors
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent k S
  let bas : Module.Basis b k (Fin 4 → k) :=
    Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hS])
  have : Finite b := Module.Finite.finite_basis bas
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Fintype.card (Fin 4) := by
    rw [← Module.finrank_eq_card_basis bas]; simp
  let e : Fin 4 ≃ b := (Fintype.equivOfCardEq hcard).symm
  choose m hmM hm using fun i : Fin 4 => hbS (e i).2
  let σ : Equiv.Perm (Fin 4) := Tuple.sort fun i => -((m i : ℤ) - N)
  let r : Fin 4 → ℤ := fun i => (m (σ i) : ℤ) - N
  have hanti : Antitone r := fun i j hij => by
    have := Tuple.monotone_sort (fun i => -((m i : ℤ) - N)) hij
    simp only [Function.comp_apply] at this
    change (m (σ j) : ℤ) - N ≤ (m (σ i) : ℤ) - N
    simp only [σ]; omega
  let R : Matrix (Fin 4) (Fin 4) k := Matrix.of fun i => ((e (σ i) : b) : Fin 4 → k)
  have hRli : LinearIndependent k R.row :=
    hbli.comp (fun i => e (σ i)) (e.injective.comp σ.injective)
  have hRdet : R.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det R).mp (Matrix.linearIndependent_row_iff_isUnit.mp hRli)).ne_zero
  let c : Fin 4 → k := Function.update 1 0 R.det⁻¹
  let P : Matrix (Fin 4) (Fin 4) k := Rᵀ * Matrix.diagonal c
  have hPdet : P.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [c, hRdet]
  have hcomm : ∀ t, (ρ.toHom t : Matrix (Fin 4) (Fin 4) k) * P = P * diagMat r t := by
    intro t
    have h1 : (ρ.toHom t : Matrix (Fin 4) (Fin 4) k) * Rᵀ = Rᵀ * diagMat r t := by
      ext i j
      have := congrFun (hact _ (m (σ j)) (hmM (σ j)) (hm (σ j)) t) i
      rw [diagMat, Matrix.mul_diagonal]
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, R, r, mul_comm] using this
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp [diagMat, Matrix.diagonal_mul_diagonal, mul_comm]
  have hr : ∑ i, r i = 0 := by
    refine eq_zero_of_zpow_eq_one (k := k) fun t => ?_
    have := congrArg Matrix.det (hcomm t)
    rw [Matrix.det_mul (ρ.toHom t : Matrix (Fin 4) (Fin 4) k) P, Matrix.det_mul P (diagMat r t),
      hPdet, Matrix.SpecialLinearGroup.det_coe, det_diagMat] at this
    apply Units.ext
    simpa using this.symm
  let g : SL(4, k) := ⟨P, hPdet⟩
  have hg : ∀ t, ρ.toHom t * g = g * (diagPS r hr).toHom t := fun t => Subtype.ext (hcomm t)
  refine ⟨g⁻¹, r, hr, hanti, fun t => ?_⟩
  rw [inv_inv, mul_assoc, hg t, inv_mul_cancel_left]

lemma diagPS_zero_toHom (hr : ∑ i, (0 : Fin 4 → ℤ) i = 0) (t : kˣ) :
    (diagPS (k := k) 0 hr).toHom t = 1 := by
  apply Subtype.ext
  rw [coe_diagPS]
  simp [diagMat]

end CubicGIT
