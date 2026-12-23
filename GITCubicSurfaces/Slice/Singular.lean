import GITCubicSurfaces.Slice.Determinant

/-!
# Singularities and stability on the slice

Blueprint M7.10 to M7.12 (article Proposition `sing` and Corollary `slicestable`). The statements
about singular points use no project axiom; those about stability use `hilbert_mumford`.
-/

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-! ### Preliminaries -/

/-- Being of type `A_n` depends only on the point of projective space. -/
lemma IsTypeA.smul_point [Infinite k] {n : ℕ} {f : CubicForm k} {p : Fin 4 → k} (h : IsTypeA n f p)
    {c : k} (hc : c ≠ 0) : IsTypeA n f (c • p) := by
  obtain ⟨M, hM, h3, ⟨e⟩⟩ := h
  refine ⟨c • M, ?_, by rw [← h3]; rfl, ⟨?_⟩⟩
  · rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul hM
  · have h1 : localEq (c • M) f = MvPowerSeries.C (c ^ 3) * localEq M f := by
      rw [localEq, localEq, subst_smul_homog f.2, map_mul, MvPolynomial.coe_mul, algHom_C]
      congr 1
      exact MvPolynomial.coe_C _
    have hu : IsUnit (MvPowerSeries.C (σ := Fin 3) (c ^ 3)) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hc)).map _
    have h2 : Ideal.span {localEq (c • M) f} = Ideal.span {localEq M f} := by
      rw [h1]; exact Ideal.span_singleton_mul_left_unit hu _
    exact (Ideal.quotientEquivAlgOfEq k h2).trans e

lemma idx (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧
    i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by
  revert i; decide

lemma idx_cases (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by revert i j; decide

lemma sum_idx {R : Type*} [AddCommMonoid R] (f : Fin 3 → R) (i : Fin 3) :
    ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change _ = f 1 + f 2 + f 0; abel
  · change _ = f 2 + f 0 + f 1; abel

/-- The point `e_i + τ e₄`. -/
def pt (i : Fin 3) (τ : k) : Fin 4 → k := Pi.single i.castSucc 1 + Pi.single 3 τ

lemma pt_vals (i : Fin 3) (τ : k) : pt i τ i.castSucc = 1 ∧ pt i τ (i + 1).castSucc = 0 ∧
    pt i τ (i + 2).castSucc = 0 ∧ pt i τ 3 = τ := by
  fin_cases i <;> simp [pt]

omit [Field k] in
lemma ext_pt {i : Fin 3} {p q : Fin 4 → k} (h0 : p i.castSucc = q i.castSucc)
    (h1 : p (i + 1).castSucc = q (i + 1).castSucc) (h2 : p (i + 2).castSucc = q (i + 2).castSucc)
    (h3 : p 3 = q 3) : p = q := by
  funext x
  refine Fin.lastCases h3 (fun j => ?_) x
  rcases idx_cases i j with rfl | rfl | rfl <;> assumption

/-! ### The singular points -/

lemma singular_pt_iff [CharZero k] (u v : Fin 3 → k) (i : Fin 3) (τ : k) {c : k} (hc : c ≠ 0) :
    SingularAt (sliceForm u v) (c • pt i τ) ↔
      τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0 := by
  obtain ⟨t0, t1, t2, t3⟩ := pt_vals i τ
  obtain ⟨i1, i2, i3, i4, -, -, -⟩ := idx i
  rw [singularAt_slice_iff]
  have hne : c • pt i τ ≠ 0 := fun h => by
    have := congrFun h i.castSucc
    simp [t0, hc] at this
  have e0 : eval (c • pt i τ) (gForm u v (.inl i)) = c ^ 2 * (3 * u i + 2 * v i * τ) := by
    simp [gForm, lf, t0, t1, t2, t3]; ring
  have e1 : eval (c • pt i τ) (gForm u v (.inl (i + 1))) = 0 := by
    simp [gForm, i1, i2, t1, t2]
  have e2 : eval (c • pt i τ) (gForm u v (.inl (i + 2))) = 0 := by
    simp [gForm, i3, i4, t1, t2]
  have e3 : eval (c • pt i τ) (gForm u v (.inr none)) = c ^ 2 * (3 * τ ^ 2 + v i) := by
    simp only [gForm, sum_idx _ i]
    simp [t0, t1, t2, t3]; ring
  have hall : (∀ j, eval (c • pt i τ) (gForm u v (.inl j)) = 0) ↔ 3 * u i + 2 * v i * τ = 0 := by
    constructor
    · intro h
      have := h i
      rw [e0] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hc)
    · intro h j
      rcases idx_cases i j with rfl | rfl | rfl
      · rw [e0, h, mul_zero]
      · exact e1
      · exact e2
  rw [hall, e3, mul_eq_zero, or_iff_right (pow_ne_zero 2 hc)]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨?_, h2⟩
    have : (3 : k) * (τ ^ 3 + v i * τ + u i) = 0 := by linear_combination h1 + τ * h2
    exact (mul_eq_zero.mp this).resolve_left three_ne_zero
  · rintro ⟨h1, h2⟩
    exact ⟨hne, by linear_combination 3 * h1 - τ * h2, h2⟩

/-- A singular point in the good chart lies on a coordinate line through `e₄`. -/
lemma singular_shape [CharZero k] {u v : Fin 3 → k} {p : Fin 4 → k}
    (hp : SingularAt (sliceForm u v) p) {i : Fin 3} (hi : p i.castSucc ≠ 0)
    (hgood : p i.castSucc ^ 2 ≠ eval p (lf u v (i + 1)) * eval p (lf u v (i + 2))) :
    p = p i.castSucc • pt i (p 3 / p i.castSucc) := by
  obtain ⟨-, h, -⟩ := (singularAt_slice_iff u v p).mp hp
  obtain ⟨i1, i2, i3, i4, -, -, -⟩ := idx i
  have h1 := h (i + 1)
  have h2 := h (i + 2)
  simp only [gForm, i1, i2, i3, i4, map_add, map_mul, eval_X] at h1 h2
  set A := eval p (lf u v (i + 1))
  set B := eval p (lf u v (i + 2))
  have y0 : p (i + 1).castSucc = 0 := by
    have : p (i + 1).castSucc * (p i.castSucc ^ 2 - A * B) = 0 := by
      linear_combination p i.castSucc * h2 - B * h1
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hgood)
  have z0 : p (i + 2).castSucc = 0 := by
    rw [y0, zero_mul, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hi
  obtain ⟨t0, t1, t2, t3⟩ := pt_vals i (p 3 / p i.castSucc)
  refine ext_pt (i := i) ?_ ?_ ?_ ?_
  · simp [t0]
  · simp [t1, y0]
  · simp [t2, z0]
  · rw [Pi.smul_apply, t3, smul_eq_mul]; field_simp

/-! ### The types -/

/-- Coordinates at a singular point `e_i + τ e₄` of `F_{u,v}`. -/
lemma slice_chart (u v : Fin 3 → k) (i : Fin 3) (τ : k) (h1 : τ ^ 3 + v i * τ + u i = 0)
    (h2 : 3 * τ ^ 2 + v i = 0) : ∃ M : Matrix (Fin 4) (Fin 4) k, M.det ≠ 0 ∧ M 3 = pt i τ ∧
      IsCone (subst M (sliceForm u v).1)
        (X 0 * X 1 + C (τ * v (i + 1)) * X 0 ^ 2 + C (τ * v (i + 2)) * X 1 ^ 2 + C (3 * τ) * X 2 ^ 2)
        (C (u (i + 1)) * X 0 ^ 3 + C (u (i + 2)) * X 1 ^ 3 + C (v (i + 1)) * (X 0 ^ 2 * X 2) +
          C (v (i + 2)) * (X 1 ^ 2 * X 2) + X 2 ^ 3) := by
  let M : Matrix (Fin 4) (Fin 4) k := Matrix.of ![Pi.single (i + 1).castSucc 1,
    Pi.single (i + 2).castSucc 1, Pi.single 3 1, pt i τ]
  have hdet : M.det ≠ 0 := by
    fin_cases i <;>
    simp [M, pt, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Pi.single_apply]
  have x0 : subst M (X i.castSucc) = X 3 := by
    fin_cases i <;> simp [subst_X, M, pt, Fin.sum_univ_four]
  have x1 : subst M (X (i + 1).castSucc) = X 0 := by
    fin_cases i <;> simp [subst_X, M, pt, Fin.sum_univ_four]
  have x2 : subst M (X (i + 2).castSucc) = X 1 := by
    fin_cases i <;> simp [subst_X, M, pt, Fin.sum_univ_four]
  have x3 : subst M (X 3) = X 2 + C τ * X 3 := by
    fin_cases i <;> simp [subst_X, M, pt, Fin.sum_univ_four]
  have hF : (sliceForm u v).1 = X i.castSucc * X (i + 1).castSucc * X (i + 2).castSucc + X 3 ^ 3 +
      ∑ j : Fin 3, (C (u j) * X j.castSucc ^ 3 + C (v j) * (X j.castSucc ^ 2 * X 3)) := by
    have : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) k) =
        X i.castSucc * X (i + 1).castSucc * X (i + 2).castSucc := by
      fin_cases i
      · rfl
      · change _ = X 1 * X 2 * X 0; ring
      · change _ = X 2 * X 0 * X 1; ring
    rw [← this]; rfl
  have c1 : (C τ ^ 3 + C (v i) * C τ + C (u i) : MvPolynomial (Fin 4) k) = 0 := by
    rw [← C_pow, ← C_mul, ← C_add, ← C_add, h1, C_0]
  have c2 : (3 * C τ ^ 2 + C (v i) : MvPolynomial (Fin 4) k) = 0 := by
    have h3 : (3 : MvPolynomial (Fin 4) k) = C 3 := (map_ofNat C 3).symm
    rw [h3, ← C_pow, ← C_mul, ← C_add, h2, C_0]
  have hsq : ∀ j : Fin 3, (X j ^ 2 : MvPolynomial (Fin 3) k).IsHomogeneous 2 := fun j => by
    simpa using (isHomogeneous_X k j).pow 2
  have hcu : ∀ j : Fin 3, (X j ^ 3 : MvPolynomial (Fin 3) k).IsHomogeneous 3 := fun j => by
    simpa using (isHomogeneous_X k j).pow 3
  refine ⟨M, hdet, rfl, ⟨?_, ?_, ?_⟩⟩
  · exact ((((isHomogeneous_X k 0).mul (isHomogeneous_X k 1)).add ((hsq 0).C_mul _)).add
      ((hsq 1).C_mul _)).add ((hsq 2).C_mul _)
  · exact (((((hcu 0).C_mul _).add ((hcu 1).C_mul _)).add
      (((hsq 0).mul (isHomogeneous_X k 2)).C_mul _)).add
      (((hsq 1).mul (isHomogeneous_X k 2)).C_mul _)).add (hcu 2)
  · rw [hF, sum_idx _ i]
    have hC : ∀ r : k, subst M (C r) = C r := fun r => by rw [algHom_C]; rfl
    have h3 : (C 3 : MvPolynomial (Fin 4) k) = 3 := map_ofNat C 3
    simp only [map_add, map_mul, map_pow, x0, x1, x2, x3, hC, rename_X, rename_C, h3,
      show Fin.castSucc (0 : Fin 3) = 0 from rfl, show Fin.castSucc (1 : Fin 3) = 1 from rfl,
      show Fin.castSucc (2 : Fin 3) = 2 from rfl]
    linear_combination (X 3 ^ 3) * c1 + (X 3 ^ 2 * X 2) * c2

/-- A singular point whose quadratic part has no translations is of type `A₁`. -/
lemma isTypeA_one_of_nondegenerate [IsAlgClosed k] [CharZero k] {f : CubicForm k}
    {M : Matrix (Fin 4) (Fin 4) k} (hM : M.det ≠ 0) {Q c : MvPolynomial (Fin 3) k}
    (h : IsCone (subst M f.1) Q c)
    (hQ : ∀ a : Fin 3 → k, (∀ v, eval (v + a) Q = eval v Q) → a = 0) : IsTypeA 1 f (M 3) := by
  obtain ⟨L, hL, hn⟩ := quad_normal h.hQ
  have hM' : (ext3 L * M).det ≠ 0 := by
    rw [Matrix.det_mul, det_ext3]; exact mul_ne_zero hL hM
  have h' : IsCone (subst (ext3 L * M) f.1) (lin3 L Q) (lin3 L c) := by
    rw [subst_mul]; exact h.subst_ext3 L
  have hbad : (∀ v, eval (v + Pi.single 2 1) (lin3 L Q) = eval v (lin3 L Q)) → False := by
    intro hv
    have h0 : L 2 = 0 := by
      refine hQ _ fun v => ?_
      have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
      have := hv (v ᵥ* L⁻¹)
      rw [eval_lin3, eval_lin3, Matrix.add_vecMul, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one, Matrix.single_one_vecMul] at this
      exact this
    exact hL (Matrix.det_eq_zero_of_row_eq_zero 2 fun j => congrFun h0 j)
  rw [← ext3_mul_three L M]
  rcases hn with hn | hn | ⟨a, hn⟩
  · rw [hn] at h'; exact isTypeA_one hM' h'
  · exact (hbad fun v => by rw [hn]; simp).elim
  · exact (hbad fun v => by rw [hn]; simp).elim

lemma slice_type [IsAlgClosed k] [CharZero k] (u v : Fin 3 → k) (i : Fin 3) (τ : k)
    (h1 : τ ^ 3 + v i * τ + u i = 0) (h2 : 3 * τ ^ 2 + v i = 0)
    (hg : (1 : k) ≠ 2 * v (i + 1) * τ * (2 * v (i + 2) * τ)) :
    ((u i, v i) ≠ (0, 0) → IsTypeA 1 (sliceForm u v) (pt i τ)) ∧
      ((u i, v i) = (0, 0) → IsTypeA 2 (sliceForm u v) (pt i τ)) := by
  obtain ⟨M, hM, h3, hc⟩ := slice_chart u v i τ h1 h2
  constructor
  · intro hne
    have hτ : τ ≠ 0 := by
      rintro rfl
      have hv : v i = 0 := by linear_combination h2
      exact hne (Prod.ext (by rw [hv] at h1; linear_combination h1) hv)
    rw [← h3]
    refine isTypeA_one_of_nondegenerate hM hc fun a ha => ?_
    have a0 := ha 0
    have a1 := ha (Pi.single 0 1)
    have a2 := ha (Pi.single 1 1)
    have a3 := ha (Pi.single 2 1)
    simp at a0 a1 a2 a3
    have e2 : a 2 = 0 := by
      have : (6 * τ) * a 2 = 0 := by linear_combination a3 - a0
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hτ)
    have b1 : a 1 + 2 * (τ * v (i + 1)) * a 0 = 0 := by linear_combination a1 - a0
    have b0 : a 0 + 2 * (τ * v (i + 2)) * a 1 = 0 := by linear_combination a2 - a0
    have e1 : a 1 = 0 := by
      have : a 1 * (1 - 2 * v (i + 1) * τ * (2 * v (i + 2) * τ)) = 0 := by
        linear_combination b1 - 2 * (τ * v (i + 1)) * b0
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hg)
    have e0 : a 0 = 0 := by rw [e1] at b0; linear_combination b0
    funext j; fin_cases j <;> assumption
  · intro h0
    have hv : v i = 0 := congrArg Prod.snd h0
    have hτ : τ = 0 := by
      have : (3 : k) * τ ^ 2 = 0 := by rw [hv] at h2; linear_combination h2
      simpa using this
    rw [← h3]
    refine isTypeA_two hM (c := C (u (i + 1)) * X 0 ^ 3 + C (u (i + 2)) * X 1 ^ 3 +
      C (v (i + 1)) * (X 0 ^ 2 * X 2) + C (v (i + 2)) * (X 1 ^ 2 * X 2) + X 2 ^ 3) ?_ (by simp)
    have e : (X 0 * X 1 + C (τ * v (i + 1)) * X 0 ^ 2 + C (τ * v (i + 2)) * X 1 ^ 2 +
        C (3 * τ) * X 2 ^ 2 : MvPolynomial (Fin 3) k) = X 0 * X 1 := by rw [hτ]; simp
    rwa [e] at hc

/-- Double roots of `τ³ + vτ + u` and the discriminant. -/
lemma double_root [CharZero k] (u v : k) :
    (4 * v ^ 3 + 27 * u ^ 2 ≠ 0 → ¬ ∃ τ : k, τ ^ 3 + v * τ + u = 0 ∧ 3 * τ ^ 2 + v = 0) ∧
    (4 * v ^ 3 + 27 * u ^ 2 = 0 → ∃! τ : k, τ ^ 3 + v * τ + u = 0 ∧ 3 * τ ^ 2 + v = 0) := by
  constructor
  · rintro hne ⟨τ, h1, h2⟩
    apply hne
    have hv : v = -3 * τ ^ 2 := by linear_combination h2
    have hu : u = 2 * τ ^ 3 := by rw [hv] at h1; linear_combination h1
    rw [hu, hv]; ring
  · intro h
    by_cases hv : v = 0
    · subst hv
      have hu : u = 0 := by
        have : (27 : k) * u ^ 2 = 0 := by linear_combination h
        simpa using this
      subst hu
      refine ⟨0, by simp, fun τ ⟨_, h2⟩ => ?_⟩
      have : (3 : k) * τ ^ 2 = 0 := by linear_combination h2
      simpa using this
    · have h2v : (2 : k) * v ≠ 0 := mul_ne_zero two_ne_zero hv
      have r2 : 3 * (-3 * u / (2 * v)) ^ 2 + v = 0 := by
        field_simp
        linear_combination h
      have r1 : 3 * u + 2 * v * (-3 * u / (2 * v)) = 0 := by field_simp; ring
      refine ⟨-3 * u / (2 * v), ⟨?_, r2⟩, fun τ ⟨h1, h2⟩ => ?_⟩
      · have : (3 : k) * ((-3 * u / (2 * v)) ^ 3 + v * (-3 * u / (2 * v)) + u) = 0 := by
          linear_combination (-3 * u / (2 * v)) * r2 + r1
        exact (mul_eq_zero.mp this).resolve_left three_ne_zero
      · rw [eq_div_iff h2v]
        linear_combination 3 * h1 - τ * h2

/-- Prop. `sing` and Cor. `slicestable`, on one `H`-stable principal open neighbourhood of `0`. -/
theorem thmC_sing [IsAlgClosed k] [CharZero k] :
    ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant θ ∧ constantCoeff θ ≠ 0 ∧
      ∀ u v : Fin 3 → k, eval (Sum.elim u v) θ ≠ 0 →
        (∀ p, SingularAt (sliceForm u v) p ↔ ∃ (i : Fin 3) (τ c : k), c ≠ 0 ∧
          p = c • (Pi.single i.castSucc 1 + Pi.single 3 τ) ∧
          τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0) ∧
        (∀ i, (4 * v i ^ 3 + 27 * u i ^ 2 ≠ 0 →
            ¬ ∃ τ, τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0) ∧
          (4 * v i ^ 3 + 27 * u i ^ 2 = 0 →
            ∃! τ, τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0)) ∧
        (∀ i τ, τ ^ 3 + v i * τ + u i = 0 → 3 * τ ^ 2 + v i = 0 →
          ((u i, v i) ≠ (0, 0) →
            IsTypeA 1 (sliceForm u v) (Pi.single i.castSucc 1 + Pi.single 3 τ)) ∧
          ((u i, v i) = (0, 0) →
            IsTypeA 2 (sliceForm u v) (Pi.single i.castSucc 1 + Pi.single 3 τ))) ∧
        Semistable (sliceForm u v) ∧
        (Stable (sliceForm u v) ↔ ∀ i, (u i, v i) ≠ (0, 0)) := by
  obtain ⟨θ, hinv, h0, hgood⟩ := exists_theta (k := k)
  refine ⟨θ, hinv, h0, fun u v hθ => ?_⟩
  have hs : ∀ p, SingularAt (sliceForm u v) p ↔ ∃ (i : Fin 3) (τ c : k), c ≠ 0 ∧
      p = c • pt i τ ∧ τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0 := by
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi, hi2⟩ := hgood u v hθ p hp
      have e := singular_shape hp hi hi2
      refine ⟨i, p 3 / p i.castSucc, p i.castSucc, hi, e, ?_⟩
      rw [e] at hp
      exact (singular_pt_iff u v i _ hi).mp hp
    · rintro ⟨i, τ, c, hc, rfl, h⟩
      exact (singular_pt_iff u v i τ hc).mpr h
  have ht : ∀ i τ, τ ^ 3 + v i * τ + u i = 0 → 3 * τ ^ 2 + v i = 0 →
      ((u i, v i) ≠ (0, 0) → IsTypeA 1 (sliceForm u v) (pt i τ)) ∧
        ((u i, v i) = (0, 0) → IsTypeA 2 (sliceForm u v) (pt i τ)) := by
    intro i τ h1 h2
    refine slice_type u v i τ h1 h2 ?_
    have hp : SingularAt (sliceForm u v) (pt i τ) := by
      have := (singular_pt_iff u v i τ one_ne_zero).mpr ⟨h1, h2⟩
      rwa [one_smul] at this
    obtain ⟨t0, t1, t2, t3⟩ := pt_vals i τ
    obtain ⟨j, hj, hj2⟩ := hgood u v hθ _ hp
    rcases idx_cases i j with rfl | rfl | rfl
    · simpa [lf, t0, t1, t2, t3] using hj2
    · exact absurd t1 hj
    · exact absurd t2 hj
  have hne : sliceForm u v ≠ 0 := by
    intro h
    have := congrArg (fun f : CubicForm k => eval (Pi.single 3 1) f.1) h
    simp [sliceForm, Fin.sum_univ_three] at this
  refine ⟨hs, fun i => double_root (u i) (v i), ht, ?_, ?_⟩
  · rw [semistable_iff_singular _ hne]
    intro p hp
    obtain ⟨i, τ, c, hc, rfl, h1, h2⟩ := (hs p).mp hp
    by_cases h : (u i, v i) = (0, 0)
    · exact .inr (((ht i τ h1 h2).2 h).smul_point hc)
    · exact .inl (((ht i τ h1 h2).1 h).smul_point hc)
  · rw [stable_iff_singular _ hne]
    constructor
    · intro H i hi
      have hu : u i = 0 := congrArg Prod.fst hi
      have hv : v i = 0 := congrArg Prod.snd hi
      have e1 : (0 : k) ^ 3 + v i * 0 + u i = 0 := by rw [hu]; ring
      have e2 : 3 * (0 : k) ^ 2 + v i = 0 := by rw [hv]; ring
      have hp : SingularAt (sliceForm u v) (pt i 0) := (hs _).mpr
        ⟨i, 0, 1, one_ne_zero, (one_smul _ _).symm, e1, e2⟩
      exact not_isTypeA_two_of_one hp (H _ hp) ((ht i 0 e1 e2).2 hi)
    · intro H p hp
      obtain ⟨i, τ, c, hc, rfl, h1, h2⟩ := (hs p).mp hp
      exact ((ht i τ h1 h2).1 (H i)).smul_point hc

/-- Cor. `slicestable`, last statement: near `0`, the forms `F_{u,v}` with some
`(u_i, v_i) = (0, 0)` lie over the point `o` of `Mbar` (blueprint M7.12). -/
theorem thmC_over_o [IsAlgClosed k] [CharZero k] :
    ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant θ ∧ constantCoeff θ ≠ 0 ∧
      ∀ u v : Fin 3 → k, eval (Sum.elim u v) θ ≠ 0 →
        (GITEquiv (sliceForm u v) f₀ ↔ ∃ i, (u i, v i) = (0, 0)) := by
  obtain ⟨θ, hinv, h0, H⟩ := thmC_sing (k := k)
  refine ⟨θ, hinv, h0, fun u v hθ => ?_⟩
  obtain ⟨-, -, -, hss, hst⟩ := H u v hθ
  rw [gitEquiv_f₀_iff hss, hst]
  push Not
  rfl

end CubicGIT
