import GITCubicSurfaces.Families.Support

/-!
# Ternary quadratic forms

Blueprint item M3.2. Coordinate changes in three variables and the normal forms
`XY + Z²`, `XY`, `aX²`. No project axiom is used.
-/

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- Linear substitution in three variables, with the convention of `subst`. -/
noncomputable def lin3 (L : Matrix (Fin 3) (Fin 3) k) :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  aeval fun j => ∑ i, C (L i j) * X i

lemma lin3_X (L : Matrix (Fin 3) (Fin 3) k) (j : Fin 3) : lin3 L (X j) = ∑ i, C (L i j) * X i := by
  simp [lin3]

lemma eval_lin3 (L : Matrix (Fin 3) (Fin 3) k) (v : Fin 3 → k) (p : MvPolynomial (Fin 3) k) :
    eval v (lin3 L p) = eval (v ᵥ* L) p := by
  have : (eval v).comp (lin3 L).toRingHom = eval (v ᵥ* L) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [lin3]
    · intro j
      change eval v (lin3 L (X j)) = _
      simp [lin3_X, Matrix.vecMul, dotProduct, mul_comm]
  exact congrArg (· p) (congrArg DFunLike.coe this)

lemma lin3_homog (L : Matrix (Fin 3) (Fin 3) k) {p : MvPolynomial (Fin 3) k} {n : ℕ}
    (hp : p.IsHomogeneous n) : (lin3 L p).IsHomogeneous n := by
  have := hp.aeval (fun j => ∑ i, C (L i j) * X i) (n := 1) (fun j =>
    IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X k i).C_mul _)
  simpa [lin3] using this

/-- The quadratic form with the given six coefficients, as a function. -/
def qf (a b c d e f : k) (v : Fin 3 → k) : k :=
  a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 + d * (v 0 * v 1) + e * (v 0 * v 2) + f * (v 1 * v 2)

/-- A quadratic form is given by six coefficients. -/
lemma exists_qf {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) :
    ∃ a b c d e f : k, ∀ v, eval v Q = qf a b c d e f v := by
  have hB : ∃ B : Matrix (Fin 3) (Fin 3) k, ∀ v, eval v Q = ∑ i, ∑ j, B i j * (v i * v j) := by
    have hQ' : Q ∈ (homogeneousSubmodule (Fin 3) k 1) ^ 2 := by
      rw [homogeneousSubmodule_one_pow]; exact hQ
    rw [pow_two, homogeneousSubmodule_one_eq_span_X, Submodule.span_mul_span] at hQ'
    clear hQ
    induction hQ' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
      refine ⟨Matrix.single i j 1, fun v => ?_⟩
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Matrix.single, hl.symm]
      · simp
      · intro l _ hl; simp [Matrix.single, hl.symm]
      · simp
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, hA⟩ := hx
      obtain ⟨B, hB⟩ := hy
      refine ⟨A + B, fun v => ?_⟩
      rw [map_add, hA, hB]
      simp only [Fin.sum_univ_three, Matrix.add_apply]; ring
    | smul r x _ hx =>
      obtain ⟨A, hA⟩ := hx
      refine ⟨r • A, fun v => ?_⟩
      rw [smul_eval, hA]
      simp only [Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨B, hB⟩ := hB
  refine ⟨B 0 0, B 1 1, B 2 2, B 0 1 + B 1 0, B 0 2 + B 2 0, B 1 2 + B 2 1, fun v => ?_⟩
  rw [hB]; simp only [Fin.sum_univ_three, qf]; ring

/-- `q` becomes one of the three normal forms after an invertible linear change. -/
def HasNormal (q : (Fin 3 → k) → k) : Prop :=
  ∃ L : Matrix (Fin 3) (Fin 3) k, L.det ≠ 0 ∧
    ((∀ v, q (v ᵥ* L) = v 0 * v 1 + v 2 ^ 2) ∨ (∀ v, q (v ᵥ* L) = v 0 * v 1) ∨
      ∃ a, ∀ v, q (v ᵥ* L) = a * v 0 ^ 2)

lemma HasNormal.of_comp {q q' : (Fin 3 → k) → k} (L : Matrix (Fin 3) (Fin 3) k) (hL : L.det ≠ 0)
    (h : ∀ v, q (v ᵥ* L) = q' v) (H : HasNormal q') : HasNormal q := by
  obtain ⟨M, hM, H⟩ := H
  refine ⟨M * L, by rw [Matrix.det_mul]; exact mul_ne_zero hM hL, ?_⟩
  simpa only [← Matrix.vecMul_vecMul, h] using H

lemma vecMul_of3 (v : Fin 3 → k) (a b c d e f g h i : k) :
    v ᵥ* !![a, b, c; d, e, f; g, h, i] =
      ![v 0 * a + v 1 * d + v 2 * g, v 0 * b + v 1 * e + v 2 * h, v 0 * c + v 1 * f + v 2 * i] := by
  ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]

lemma normal_XYcZ [IsAlgClosed k] (c : k) : HasNormal (qf 0 0 c 1 0 0) := by
  by_cases hc : c = 0
  · exact ⟨1, by simp, Or.inr (Or.inl fun v => by simp [qf, hc])⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) two_pos
    have hr0 : r ≠ 0 := by rintro rfl; exact hc (by rw [← hr]; simp)
    refine ⟨!![1, 0, 0; 0, 1, 0; 0, 0, r⁻¹], by simp [Matrix.det_fin_three, hr0], Or.inl fun v => ?_⟩
    rw [vecMul_of3]
    simp only [qf, Matrix.cons_val, ← hr]
    field_simp
    ring

lemma normal_y [IsAlgClosed k] (b c f : k) : HasNormal (qf 0 b c 1 0 f) := by
  refine HasNormal.of_comp !![1, 0, 0; -b, 1, 0; -f, 0, 1] (by simp [Matrix.det_fin_three])
    (fun v => ?_) (normal_XYcZ c)
  rw [vecMul_of3]; simp only [qf, Matrix.cons_val]; ring

/-- Zero of a binary quadratic form. -/
lemma exists_binary_zero [IsAlgClosed k] [CharZero k] (a b d : k) :
    ∃ s t : k, (s ≠ 0 ∨ t ≠ 0) ∧ a * s ^ 2 + b * t ^ 2 + d * (s * t) = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (discrim a d b) (n := 2) two_pos
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨r, by rw [← hr, pow_two]⟩
    exact ⟨x, 1, Or.inr one_ne_zero, by linear_combination hx⟩

lemma normal_zf [IsAlgClosed k] (c f : k) : HasNormal (qf 0 0 c 0 0 f) := by
  by_cases hf : f = 0
  · refine ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], by simp [Matrix.det_fin_three],
      Or.inr (Or.inr ⟨c, fun v => ?_⟩)⟩
    rw [vecMul_of3]; simp only [qf, Matrix.cons_val, hf]; ring
  · refine ⟨!![0, -c / f, 1; 0, 1 / f, 0; 1, 0, 0], by simp [Matrix.det_fin_three, hf],
      Or.inr (Or.inl fun v => ?_)⟩
    rw [vecMul_of3]; simp only [qf, Matrix.cons_val]; field_simp; ring

lemma normal_a0 [IsAlgClosed k] [CharZero k] (b c d e f : k) : HasNormal (qf 0 b c d e f) := by
  by_cases h : d = 0 ∧ e = 0
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨s, t, hst, hz⟩ := exists_binary_zero b c f
    obtain ⟨p, r, hpr⟩ := exists_complement hst
    refine HasNormal.of_comp !![1, 0, 0; 0, s, t; 0, p, r]
      (by simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
          intro h0; exact one_ne_zero (α := k) (by linear_combination -hpr - h0))
      (fun v => ?_) (normal_zf (b * p ^ 2 + c * r ^ 2 + f * (p * r))
        (2 * b * s * p + 2 * c * t * r + f * (s * r + t * p)))
    rw [vecMul_of3]; simp only [qf, Matrix.cons_val]
    linear_combination v 1 ^ 2 * hz
  · obtain ⟨p, r, hpr⟩ := exists_complement (s := e) (t := d) (by tauto)
    refine HasNormal.of_comp !![1, 0, 0; 0, p, -r; 0, -e, d]
      (by simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
          intro h0; exact one_ne_zero (α := k) (by linear_combination -hpr + h0))
      (fun v => ?_) (normal_y (b * p ^ 2 + c * r ^ 2 - f * (p * r))
        (b * e ^ 2 + c * d ^ 2 - f * (e * d)) (-2 * b * p * e - 2 * c * r * d + f * (p * d + r * e)))
    rw [vecMul_of3]; simp only [qf, Matrix.cons_val]
    linear_combination v 0 * v 1 * hpr

lemma normal_qf [IsAlgClosed k] [CharZero k] (a b c d e f : k) : HasNormal (qf a b c d e f) := by
  obtain ⟨s, t, hst, hz⟩ := exists_binary_zero a b d
  obtain ⟨p, r, hpr⟩ := exists_complement hst
  refine HasNormal.of_comp !![s, t, 0; p, r, 0; 0, 0, 1]
    (by simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
        intro h0; exact one_ne_zero (α := k) (by linear_combination -hpr - h0))
    (fun v => ?_) (normal_a0 (a * p ^ 2 + b * r ^ 2 + d * (p * r)) c
      (2 * a * s * p + 2 * b * t * r + d * (s * r + t * p)) (e * s + f * t) (e * p + f * r))
  rw [vecMul_of3]; simp only [qf, Matrix.cons_val]
  linear_combination v 0 ^ 2 * hz

/-- **Normal forms of ternary quadratic forms** (blueprint M3.2). -/
theorem quad_normal [IsAlgClosed k] [CharZero k] {Q : MvPolynomial (Fin 3) k}
    (hQ : Q.IsHomogeneous 2) : ∃ L : Matrix (Fin 3) (Fin 3) k, L.det ≠ 0 ∧
      (lin3 L Q = X 0 * X 1 + X 2 ^ 2 ∨ lin3 L Q = X 0 * X 1 ∨ ∃ a, lin3 L Q = C a * X 0 ^ 2) := by
  obtain ⟨a, b, c, d, e, f, hq⟩ := exists_qf hQ
  obtain ⟨L, hL, H⟩ := normal_qf a b c d e f
  refine ⟨L, hL, H.imp (fun h => ?_) (Or.imp (fun h => ?_) (fun ⟨r, h⟩ => ⟨r, ?_⟩))⟩ <;>
  · apply MvPolynomial.funext
    intro v
    rw [eval_lin3, hq, h]
    simp

/-- Normal forms of quadratic forms in `X, Y` only, by a change of `X, Y`. -/
theorem quad_normal_two [IsAlgClosed k] [CharZero k] {Q : MvPolynomial (Fin 3) k}
    (hQ : Q.IsHomogeneous 2) (h2 : ∀ v, eval v Q = eval ![v 0, v 1, 0] Q) :
    ∃ L : Matrix (Fin 3) (Fin 3) k, L.det ≠ 0 ∧ L 2 = ![0, 0, 1] ∧
      (lin3 L Q = X 0 * X 1 ∨ ∃ a, lin3 L Q = C a * X 0 ^ 2) := by
  obtain ⟨a, b, c, d, e, f, hq⟩ := exists_qf hQ
  have hq' : ∀ v, eval v Q = a * v 0 ^ 2 + b * v 1 ^ 2 + d * (v 0 * v 1) := fun v => by
    rw [h2, hq]; simp [qf]
  obtain ⟨s, t, hst, hz⟩ := exists_binary_zero a b d
  obtain ⟨p, r, hpr⟩ := exists_complement hst
  let A := a * p ^ 2 + b * r ^ 2 + d * (p * r)
  let D := 2 * a * s * p + 2 * b * t * r + d * (s * r + t * p)
  by_cases hD : D = 0
  · refine ⟨!![p, r, 0; s, t, 0; 0, 0, 1], ?_, by ext i; fin_cases i <;> rfl,
      Or.inr ⟨A, MvPolynomial.funext fun v => ?_⟩⟩
    · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
      intro h0; exact one_ne_zero (α := k) (by linear_combination -hpr + h0)
    · rw [eval_lin3, hq', vecMul_of3]
      simp only [Matrix.cons_val, map_mul, map_pow, eval_C, eval_X, A]
      linear_combination v 1 ^ 2 * hz + v 0 * v 1 * hD
  · refine ⟨!![p - A / D * s, r - A / D * t, 0; s / D, t / D, 0; 0, 0, 1], ?_,
      by ext i; fin_cases i <;> rfl, Or.inl (MvPolynomial.funext fun v => ?_)⟩
    · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
      intro h0
      have h1 : (p * t - r * s) / D = 0 := by linear_combination h0
      rw [hpr] at h1
      exact one_div_ne_zero hD h1
    · rw [eval_lin3, hq', vecMul_of3]
      simp only [Matrix.cons_val, map_mul, eval_X]
      have key : ∀ x y : k, a * (x * p + y * s) ^ 2 + b * (x * r + y * t) ^ 2 +
          d * ((x * p + y * s) * (x * r + y * t)) = A * x ^ 2 + D * (x * y) := fun x y => by
        simp only [A, D]; linear_combination y ^ 2 * hz
      have := key (v 0) (v 1 / D - v 0 * (A / D))
      have e2 : A * v 0 ^ 2 + D * (v 0 * (v 1 / D - v 0 * (A / D))) = v 0 * v 1 := by
        field_simp; ring
      rw [← e2, ← this]; ring

end CubicGIT
