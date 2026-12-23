import GITCubicSurfaces.Slice.Stabilizer
import GITCubicSurfaces.OnePS.Limits

/-!
# An invariant neighbourhood of `0` in the slice

Blueprint M7.8 and M7.9. There is an `H`-invariant polynomial `θ` on the slice, `θ(0) ≠ 0`, such
that for `θ(u,v) ≠ 0` every singular point `p` of `F_{u,v}` satisfies `p_i ≠ 0` and
`p_i² ≠ L_{i+1}(p) L_{i+2}(p)` for some `i`, with `L_j = 3 u_j x_j + 2 v_j w`. This replaces the
properness of `ℙ³` in the article. No project axiom is used.
-/

open MvPolynomial Matrix

namespace CubicGIT

universe u

section Gen
variable {R : Type*} [CommRing R]

/-- `L_i = 3 u_i x_i + 2 v_i w`. -/
noncomputable def lf (u v : Fin 3 → R) (i : Fin 3) : MvPolynomial (Fin 4) R :=
  C (3 * u i) * X i.castSucc + C (2 * v i) * X 3

/-- The four partial derivatives of `F_{u,v}` and the cubics `x_i (x_i² - L_{i+1} L_{i+2})`. -/
noncomputable def gForm (u v : Fin 3 → R) : Fin 3 ⊕ Option (Fin 3) → MvPolynomial (Fin 4) R
  | .inl i => X (i + 1).castSucc * X (i + 2).castSucc + X i.castSucc * lf u v i
  | .inr none => C 3 * X 3 ^ 2 + ∑ i, C (v i) * X i.castSucc ^ 2
  | .inr (some i) => X i.castSucc * (X i.castSucc ^ 2 - lf u v (i + 1) * lf u v (i + 2))

/-- The degrees of the seven forms. -/
def gDeg : Fin 3 ⊕ Option (Fin 3) → ℕ
  | .inl _ => 2
  | .inr none => 2
  | .inr (some _) => 3

lemma map_gForm {S : Type*} [CommRing S] (φ : R →+* S) (u v : Fin 3 → R) (j : Fin 3 ⊕ Option (Fin 3)) :
    MvPolynomial.map φ (gForm u v j) = gForm (φ ∘ u) (φ ∘ v) j := by
  have h3 : φ 3 = 3 := map_ofNat φ 3
  have h2 : φ 2 = 2 := map_ofNat φ 2
  rcases j with i | _ | i <;> simp [gForm, lf, map_sum, h2, h3]

lemma lf_homog (u v : Fin 3 → R) (i : Fin 3) : (lf u v i).IsHomogeneous 1 :=
  ((isHomogeneous_X R _).C_mul _).add ((isHomogeneous_X R _).C_mul _)

lemma gForm_homog (u v : Fin 3 → R) (j : Fin 3 ⊕ Option (Fin 3)) :
    (gForm u v j).IsHomogeneous (gDeg j) := by
  have h2 : ∀ i : Fin 4, (X i ^ 2 : MvPolynomial (Fin 4) R).IsHomogeneous 2 := fun i => by
    simpa using (isHomogeneous_X R i).pow 2
  rcases j with i | _ | i
  · exact ((isHomogeneous_X R _).mul (isHomogeneous_X R _)).add
      ((isHomogeneous_X R _).mul (lf_homog u v i))
  · exact ((h2 3).C_mul 3).add (IsHomogeneous.sum _ _ _ fun i _ => (h2 _).C_mul _)
  · exact (isHomogeneous_X R _).mul ((h2 _).sub ((lf_homog u v _).mul (lf_homog u v _)))

end Gen

variable {k : Type u} [Field k]

/-- The seven forms at a point of the slice. -/
noncomputable def gAt (s : Fin 3 ⊕ Fin 3 → k) (j : Fin 3 ⊕ Option (Fin 3)) : MvPolynomial (Fin 4) k :=
  gForm (fun i => s (.inl i)) (fun i => s (.inr i)) j

/-! ### Behaviour under the torus -/

lemma subst_diagonal_X (d : Fin 4 → k) (j : Fin 4) :
    subst (Matrix.diagonal d) (X j) = C (d j) * X j := by
  rw [subst_X, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Matrix.diagonal_apply_ne _ hij]
  · simp

lemma gAt_tact (b : Fin 3 → k) (hb : ∏ i, b i = 1) (j : Fin 3 ⊕ Option (Fin 3)) : ∃ χ : k, ∀ s,
    gAt (tact b s) j = C χ * subst (Matrix.diagonal ![b 0, b 1, b 2, 1]) (gAt s j) := by
  rw [Fin.prod_univ_three] at hb
  have hC : (C (b 0) * C (b 1) * C (b 2) : MvPolynomial (Fin 4) k) = 1 := by
    rw [← C_mul, ← C_mul, hb, C_1]
  rcases j with i | _ | i
  · refine ⟨b i, fun s => ?_⟩
    fin_cases i <;>
    · simp [gAt, gForm, lf, tact, subst_diagonal_X, algHom_C]
      first
        | linear_combination (-(X 1 * X 2)) * hC
        | linear_combination (-(X 2 * X 0)) * hC
        | linear_combination (-(X 0 * X 1)) * hC
  · refine ⟨1, fun s => ?_⟩
    simp [gAt, gForm, tact, subst_diagonal_X, algHom_C, Fin.sum_univ_three]
    ring
  · refine ⟨(b (i + 1) * b (i + 2)) ^ 3, fun s => ?_⟩
    have key : ∀ x P Q p q r : MvPolynomial (Fin 4) k, p * q * r = 1 →
        x * (x ^ 2 - q ^ 2 * P * (r ^ 2 * Q)) = (q * r) ^ 3 * (p * x * ((p * x) ^ 2 - P * Q)) := by
      intro x P Q p q r h
      linear_combination (-(x ^ 3) * ((p * q * r) ^ 2 + p * q * r + 1) + x * P * Q * (q * r) ^ 2) * h
    have hl : ∀ j, lf (fun i => tact b s (.inl i)) (fun i => tact b s (.inr i)) j = C (b j) ^ 2 *
        subst (Matrix.diagonal ![b 0, b 1, b 2, 1]) (lf (fun i => s (.inl i)) (fun i => s (.inr i)) j) := by
      intro j
      fin_cases j <;> simp [lf, tact, subst_diagonal_X, algHom_C] <;> ring
    have hx : subst (Matrix.diagonal ![b 0, b 1, b 2, 1]) (X i.castSucc) = C (b i) * X i.castSucc := by
      rw [subst_diagonal_X]; fin_cases i <;> rfl
    simp only [gAt, gForm, hl, map_mul, map_sub, map_pow, hx]
    refine key _ _ _ _ _ _ ?_
    fin_cases i <;> simp <;> linear_combination hC

/-! ### The determinant -/

/-- Monomials of degree four. -/
abbrev Mon4 : Type := {m : Fin 4 →₀ ℕ // m.degree = 4}

noncomputable instance : Fintype Mon4 := by
  have : Finite Mon4 := by
    refine Set.Finite.to_subtype (s := {m : Fin 4 →₀ ℕ | m.degree = 4}) ?_
    exact (Finsupp.finite_of_degree_le (σ := Fin 4) 4).subset fun m hm => le_of_eq hm
  exact Fintype.ofFinite Mon4

lemma eval_eq_sum_mon4 {q : MvPolynomial (Fin 4) k} (hq : q.IsHomogeneous 4) (p : Fin 4 → k) :
    eval p q = ∑ m : Mon4, q.coeff m.1 * ∏ i, p i ^ m.1 i := by
  classical
  have h : q = ∑ m : Mon4, monomial m.1 (q.coeff m.1) := by
    ext n
    rw [coeff_sum]
    by_cases hn : n.degree = 4
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hb
        rw [coeff_monomial, ite_eq_right (fun e => hb (Subtype.ext e.symm))]
      · simp
    · rw [hq.coeff_eq_zero hn, Finset.sum_eq_zero]
      intro b _
      rw [coeff_monomial, ite_eq_right (fun e => hn (by rw [e]; exact b.2))]
  conv_lhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]

lemma gForm_zero (j : Fin 3 ⊕ Option (Fin 3)) : gAt (0 : Fin 3 ⊕ Fin 3 → k) j = match j with
    | .inl i => monomial (Finsupp.single (i + 1).castSucc 1 + Finsupp.single (i + 2).castSucc 1) 1
    | .inr none => monomial (Finsupp.single 3 2) 3
    | .inr (some i) => monomial (Finsupp.single i.castSucc 3) 1 := by
  have mX : ∀ i : Fin 4, (X i : MvPolynomial (Fin 4) k) = monomial (Finsupp.single i 1) 1 :=
    fun i => rfl
  rcases j with i | _ | i
  · simp [gAt, gForm, lf, mX, monomial_mul_monomial]
  · simp only [gAt, gForm, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  · simp only [gAt, gForm, lf, Pi.zero_apply, mul_zero, map_zero, zero_mul, add_zero, sub_zero]
    rw [← X_pow_eq_monomial]; ring

/-- Each monomial of degree four is a multiple of one of the seven forms at `0`. -/
lemma exists_row [CharZero k] (m : Mon4) : ∃ (j : Fin 3 ⊕ Option (Fin 3)) (n : Fin 4 →₀ ℕ) (c : k),
    c ≠ 0 ∧ n.degree + gDeg j = 4 ∧ monomial n 1 * gAt (0 : Fin 3 ⊕ Fin 3 → k) j = monomial m.1 c := by
  obtain ⟨m, hm⟩ := m
  have hs : m 0 + m 1 + m 2 + m 3 = 4 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hm; exact hm
  have fin : ∀ (j : Fin 3 ⊕ Option (Fin 3)) (e : Fin 4 →₀ ℕ) (c : k), c ≠ 0 → e.degree = gDeg j →
      gAt (0 : Fin 3 ⊕ Fin 3 → k) j = monomial e c → e ≤ m → ∃ (j : Fin 3 ⊕ Option (Fin 3))
        (n : Fin 4 →₀ ℕ) (c : k), c ≠ 0 ∧ n.degree + gDeg j = 4 ∧
          monomial n 1 * gAt (0 : Fin 3 ⊕ Fin 3 → k) j = monomial m c := by
    intro j e c hc he hj hle
    refine ⟨j, m - e, c, hc, ?_, ?_⟩
    · rw [← he, ← map_add, tsub_add_cancel_of_le hle, hm]
    · rw [hj, monomial_mul_monomial, tsub_add_cancel_of_le hle, one_mul]
  by_cases h3 : 2 ≤ m 3
  · refine fin (.inr none) _ 3 three_ne_zero ?_ (gForm_zero _) ?_
    · simp [gDeg]
    · intro j; fin_cases j <;> simp <;> omega
  · have hi : ∃ i : Fin 3, (1 ≤ m (i + 1).castSucc ∧ 1 ≤ m (i + 2).castSucc) ∨ 3 ≤ m i.castSucc := by
      by_cases h12 : 1 ≤ m 1 ∧ 1 ≤ m 2
      · exact ⟨0, .inl h12⟩
      by_cases h20 : 1 ≤ m 2 ∧ 1 ≤ m 0
      · exact ⟨1, .inl h20⟩
      by_cases h01 : 1 ≤ m 0 ∧ 1 ≤ m 1
      · exact ⟨2, .inl h01⟩
      by_cases h0 : 3 ≤ m 0
      · exact ⟨0, .inr h0⟩
      by_cases h1 : 3 ≤ m 1
      · exact ⟨1, .inr h1⟩
      · exact ⟨2, .inr (by change 3 ≤ m 2; omega)⟩
    obtain ⟨i, ⟨h1, h2⟩ | h⟩ := hi
    · refine fin (.inl i) _ 1 one_ne_zero ?_ (gForm_zero _) ?_
      · simp [gDeg]
      · intro j; fin_cases i <;> fin_cases j <;> simp at h1 h2 ⊢ <;> omega
    · refine fin (.inr (some i)) _ 1 one_ne_zero ?_ (gForm_zero _) ?_
      · simp [gDeg]
      · intro j; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

/-- **The determinant** (blueprint M7.8), with its invariance under the torus. -/
theorem exists_theta₀ [CharZero k] : ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k, eval 0 θ ≠ 0 ∧
    (∀ b : Fin 3 → k, ∏ i, b i = 1 → ∀ s, eval (tact b s) θ = eval s θ) ∧
    ∀ s, eval s θ ≠ 0 → ∀ p : Fin 4 → k, (∀ j, eval p (gAt s j) = 0) → p = 0 := by
  classical
  choose J N c hc hdeg hrow using exists_row (k := k)
  let B : (Fin 3 ⊕ Fin 3 → k) → Matrix Mon4 Mon4 k := fun s =>
    Matrix.of fun m μ => (monomial (N m) 1 * gAt s (J m)).coeff μ.1
  let θ : MvPolynomial (Fin 3 ⊕ Fin 3) k := (Matrix.of fun m μ : Mon4 =>
    (monomial (N m) (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k) *
      gForm (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) (J m)).coeff μ.1).det
  have hθ : ∀ s, eval s θ = (B s).det := by
    intro s
    rw [RingHom.map_det]
    congr 1
    ext m μ
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, B, gAt]
    rw [← coeff_map, map_mul, map_monomial, map_one, map_gForm]
    congr 4 <;> · funext i; simp
  have h0 : (B 0).det = ∏ m, c m := by
    have : B 0 = Matrix.diagonal c := by
      ext m μ
      simp only [B, Matrix.of_apply, hrow, coeff_monomial, Matrix.diagonal_apply]
      by_cases e : m = μ
      · rw [ite_eq_left e, ite_eq_left (congrArg _ e.symm)]
      · rw [ite_eq_right e, ite_eq_right (fun h => e (Subtype.ext h.symm))]
    rw [this, Matrix.det_diagonal]
  have h00 : (B 0).det ≠ 0 := by rw [h0]; exact Finset.prod_ne_zero_iff.mpr fun m _ => hc m
  refine ⟨θ, by rwa [hθ], fun b hb s => ?_, fun s hs p hp => ?_⟩
  · rw [hθ, hθ]
    choose χ hχ using gAt_tact b hb
    set d : Fin 4 → k := ![b 0, b 1, b 2, 1] with hd
    have hb0 : ∀ i, b i ≠ 0 := fun i =>
      Finset.prod_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero) i (Finset.mem_univ i)
    have hd0 : ∀ i, d i ≠ 0 := by
      intro i; fin_cases i
      exacts [hb0 0, hb0 1, hb0 2, one_ne_zero]
    let w : (Fin 4 →₀ ℕ) → k := fun m => ∏ i, d i ^ m i
    have hw : ∀ m, w m ≠ 0 := fun m => Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hd0 i)
    have rel : ∀ s, (∏ m, w (N m)) * (B (tact b s)).det =
        (∏ m, χ (J m)) * (B s).det * ∏ μ : Mon4, w μ.1 := by
      intro s
      rw [← Matrix.det_diagonal, ← Matrix.det_diagonal, ← Matrix.det_diagonal, ← Matrix.det_mul,
        ← Matrix.det_mul, ← Matrix.det_mul]
      congr 1
      ext m μ
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [B, Matrix.of_apply, hχ]
      have e1 := coeff_subst_diagonal d (monomial (N m) 1 * gAt s (J m)) μ.1
      have e2 : subst (Matrix.diagonal d) (monomial (N m) 1) = C (w (N m)) * monomial (N m) 1 := by
        ext n
        rw [coeff_subst_diagonal, coeff_C_mul, coeff_monomial]
        by_cases e : n = N m
        · rw [e]
        · rw [ite_eq_right e, mul_zero, mul_zero]
      rw [map_mul, e2, mul_assoc, coeff_C_mul] at e1
      rw [show (monomial (N m) 1 * (C (χ (J m)) * subst (Matrix.diagonal d) (gAt s (J m))) :
        MvPolynomial (Fin 4) k) = C (χ (J m)) * (monomial (N m) 1 *
          subst (Matrix.diagonal d) (gAt s (J m))) by ring, coeff_C_mul]
      linear_combination χ (J m) * e1
    have r0 := rel 0
    have t0 : tact b (0 : Fin 3 ⊕ Fin 3 → k) = 0 := by
      funext x; rcases x with i | i <;> simp [tact]
    rw [t0] at r0
    have r1 : (∏ m, w (N m)) = (∏ m, χ (J m)) * ∏ μ : Mon4, w μ.1 :=
      mul_right_cancel₀ h00 (by linear_combination r0)
    have r2 : (∏ m, w (N m)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hw _
    exact mul_left_cancel₀ r2 (by linear_combination rel s - (B s).det * r1)
  · rw [hθ] at hs
    have hz : B s *ᵥ (fun μ : Mon4 => ∏ i, p i ^ μ.1 i) = 0 := by
      funext m
      have hh : (monomial (N m) 1 * gAt s (J m)).IsHomogeneous 4 := by
        have h := (isHomogeneous_monomial (1 : k) (rfl : (N m).degree = _)).mul
          (gForm_homog (fun i => s (Sum.inl i)) (fun i => s (Sum.inr i)) (J m))
        rwa [hdeg m] at h
      have := eval_eq_sum_mon4 hh p
      rw [map_mul, hp, mul_zero] at this
      exact this.symm
    have hv := Matrix.eq_zero_of_mulVec_eq_zero hs hz
    funext i
    have := congrFun hv ⟨Finsupp.single i 4, by simp⟩
    simp only [Pi.zero_apply] at this
    rw [Finset.prod_eq_single i] at this
    · simpa using this
    · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
    · simp

/-! ### Singular points of the slice -/

lemma pderiv_slice (u v : Fin 3 → k) : (∀ i : Fin 3, pderiv i.castSucc (sliceForm u v).1 =
    gForm u v (.inl i)) ∧ pderiv 3 (sliceForm u v).1 = gForm u v (.inr none) := by
  have h3 : (C 3 : MvPolynomial (Fin 4) k) = 3 := map_ofNat C 3
  have h2 : (C 2 : MvPolynomial (Fin 4) k) = 2 := map_ofNat C 2
  constructor
  · intro i
    fin_cases i <;>
    · simp [sliceForm, gForm, lf, Fin.sum_univ_three, pderiv_X, h2, h3]
      ring
  · simp [sliceForm, gForm, Fin.sum_univ_three, pderiv_X, h3]

lemma singularAt_slice_iff [CharZero k] (u v : Fin 3 → k) (p : Fin 4 → k) :
    SingularAt (sliceForm u v) p ↔ p ≠ 0 ∧ (∀ i, eval p (gForm u v (.inl i)) = 0) ∧
      eval p (gForm u v (.inr none)) = 0 := by
  obtain ⟨h1, h2⟩ := pderiv_slice u v
  constructor
  · rintro ⟨hp, -, h⟩
    exact ⟨hp, fun i => by rw [← h1, h], by rw [← h2, h]⟩
  · rintro ⟨hp, h, h3⟩
    refine ⟨hp, ?_, fun i => ?_⟩
    · have e0 := h 0
      have e1 := h 1
      have e2 := h 2
      simp [gForm, lf, Fin.sum_univ_three] at e0 e1 e2 h3
      have : (3 : k) * eval p (sliceForm u v).1 = 0 := by
        simp [sliceForm, Fin.sum_univ_three]
        linear_combination (p 0 * e0 + p 1 * e1 + p 2 * e2 + p 3 * h3) / 3
      exact (mul_eq_zero.mp this).resolve_left three_ne_zero
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · change eval p (pderiv 3 _) = 0; rw [h2, h3]
      · rw [h1, h]

/-- **The invariant polynomial `θ`** (blueprint M7.9). -/
theorem exists_theta [CharZero k] : ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k,
    HInvariant θ ∧ constantCoeff θ ≠ 0 ∧ ∀ u v : Fin 3 → k, eval (Sum.elim u v) θ ≠ 0 →
      ∀ p, SingularAt (sliceForm u v) p → ∃ i : Fin 3, p i.castSucc ≠ 0 ∧
        p i.castSucc ^ 2 ≠ eval p (lf u v (i + 1)) * eval p (lf u v (i + 2)) := by
  obtain ⟨θ₀, h0, hT, hgood⟩ := exists_theta₀ (k := k)
  let θ : MvPolynomial (Fin 3 ⊕ Fin 3) k := ∏ σ : Equiv.Perm (Fin 3), rename (Sum.map σ σ) θ₀
  have hev : ∀ s, eval s θ = ∏ σ : Equiv.Perm (Fin 3), eval (s ∘ Sum.map σ σ) θ₀ := fun s => by
    simp only [θ, map_prod, eval_rename]
  refine ⟨θ, ?_, ?_, ?_⟩
  · intro τ a ha s
    rw [hev, hev, ← Equiv.prod_comp (Equiv.mulLeft τ)]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have : sliceAct τ a s ∘ Sum.map (Equiv.mulLeft τ σ) (Equiv.mulLeft τ σ) =
        tact (a ∘ σ) (s ∘ Sum.map σ σ) := by
      funext x; rcases x with i | i <;> simp [sliceAct, tact]
    rw [this]
    exact hT _ (by rw [← ha]; exact Equiv.prod_comp σ a) _
  · rw [← eval_zero, hev]
    refine Finset.prod_ne_zero_iff.mpr fun σ _ => ?_
    exact h0
  · intro u v hθ p hp
    rw [hev] at hθ
    have h1 := Finset.prod_ne_zero_iff.mp hθ 1 (Finset.mem_univ _)
    have e : (Sum.elim u v ∘ Sum.map (1 : Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3))) =
        Sum.elim u v := by
      funext x; rcases x with i | i <;> rfl
    rw [e] at h1
    obtain ⟨hp0, h2, h3⟩ := (singularAt_slice_iff u v p).mp hp
    by_contra hcon
    push Not at hcon
    refine hp0 (hgood _ h1 p ?_)
    rintro (i | _ | i)
    · exact h2 i
    · exact h3
    · change eval p (gForm u v (.inr (some i))) = 0
      simp only [gForm, map_mul, map_sub, map_pow, eval_X]
      by_cases hi : p i.castSucc = 0
      · rw [hi, zero_mul]
      · rw [hcon i hi, sub_self, mul_zero]

end CubicGIT
