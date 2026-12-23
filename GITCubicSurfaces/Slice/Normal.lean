import GITCubicSurfaces.Defs.Slice
import GITCubicSurfaces.Families.Support

/-!
# Lemma `normal`: `V = gl₄·f₀ ⊕ W`

Blueprint M7.4. No project axiom is used.
-/

open MvPolynomial

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- Polynomials whose monomials satisfy `P`, as a subspace. -/
def suppSubmodule (P : (Fin 4 →₀ ℕ) → Prop) : Submodule k (MvPolynomial (Fin 4) k) where
  carrier := {p | Supp P p}
  add_mem' := fun ha hb => Supp.add ha hb
  zero_mem' := fun m hm => absurd (by simp) hm
  smul_mem' := fun c p hp m hm => hp m fun h => hm (by simp [h])

lemma supp_monomial {P : (Fin 4 →₀ ℕ) → Prop} {m : Fin 4 →₀ ℕ} (c : k) (h : P m) :
    Supp P (monomial m c) := fun n hn => by
  classical
  rw [coeff_monomial] at hn
  by_cases e : n = m
  · rwa [e]
  · exact absurd (ite_eq_right e) hn

/-- The monomials divisible by `yz`, `xz`, `xy` or `w²`. -/
def TMon (m : Fin 4 →₀ ℕ) : Prop :=
  (1 ≤ m 1 ∧ 1 ≤ m 2) ∨ (1 ≤ m 0 ∧ 1 ≤ m 2) ∨ (1 ≤ m 0 ∧ 1 ≤ m 1) ∨ 2 ≤ m 3

lemma pderiv_f₀ : pderiv 0 (f₀ : CubicForm k).1 = X 1 * X 2 ∧ pderiv 1 (f₀ : CubicForm k).1 = X 0 * X 2 ∧
    pderiv 2 (f₀ : CubicForm k).1 = X 0 * X 1 ∧ pderiv 3 (f₀ : CubicForm k).1 = 3 * X 3 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [f₀, pderiv_X, mul_comm]

lemma exists_single_of_degree_one {m : Fin 4 →₀ ℕ} (h : m 0 + m 1 + m 2 + m 3 = 1) :
    ∃ i, m = Finsupp.single i 1 := by
  have : m.degree = 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]; exact h
  have h0 : m ≠ 0 := by rintro rfl; simp at this
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
  refine ⟨i, ?_⟩
  simp only [FunLike.coe_zero, Pi.zero_apply] at hi
  ext j
  fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega

/-- Lemma `normal`: `V = gl₄·f₀ ⊕ W`. -/
theorem thmC_normal [CharZero k] :
    let T := Submodule.span k (Set.range fun ij : Fin 4 × Fin 4 =>
      (X ij.1 * pderiv ij.2 (f₀ : CubicForm k).1 : MvPolynomial (Fin 4) k))
    let W := Submodule.span k (Set.range fun s : Fin 3 ⊕ Fin 3 => (Sum.elim
      (fun i => X i.castSucc ^ 3) (fun i => X i.castSucc ^ 2 * X 3) s : MvPolynomial (Fin 4) k))
    Disjoint T W ∧ T ⊔ W = homogeneousSubmodule (Fin 4) k 3 := by
  intro T W
  obtain ⟨d0, d1, d2, d3⟩ := pderiv_f₀ (k := k)
  have mX : ∀ i : Fin 4, (X i : MvPolynomial (Fin 4) k) = monomial (Finsupp.single i 1) 1 :=
    fun i => rfl
  have h3 : (3 : MvPolynomial (Fin 4) k) = C 3 := (map_ofNat C 3).symm
  have hT : T ≤ suppSubmodule TMon := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change Supp TMon (X i * pderiv j (f₀ : CubicForm k).1)
    fin_cases j
    · change Supp TMon (X i * pderiv 0 (f₀ : CubicForm k).1)
      rw [d0]; simp only [mX, monomial_mul_monomial]; exact supp_monomial _ (by simp [TMon])
    · change Supp TMon (X i * pderiv 1 (f₀ : CubicForm k).1)
      rw [d1]; simp only [mX, monomial_mul_monomial]; exact supp_monomial _ (by simp [TMon])
    · change Supp TMon (X i * pderiv 2 (f₀ : CubicForm k).1)
      rw [d2]; simp only [mX, monomial_mul_monomial]; exact supp_monomial _ (by simp [TMon])
    · change Supp TMon (X i * pderiv 3 (f₀ : CubicForm k).1)
      rw [d3, h3]; simp only [mX, monomial_pow, C_mul_monomial, monomial_mul_monomial]
      exact supp_monomial _ (by simp [TMon])
  have hW : W ≤ suppSubmodule (fun m => ¬ TMon m) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i | i, rfl⟩
    · simp only [Sum.elim_inl, mX, monomial_pow]
      refine supp_monomial _ ?_
      fin_cases i <;> simp [TMon]
    · simp only [Sum.elim_inr, mX, monomial_pow, monomial_mul_monomial]
      refine supp_monomial _ ?_
      fin_cases i <;> simp [TMon]
  refine ⟨Submodule.disjoint_def.mpr fun p h1 h2 => ?_, le_antisymm (sup_le ?_ ?_) fun p hp => ?_⟩
  · ext m
    by_contra hm
    exact hW h2 m hm (hT h1 m hm)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact (isHomogeneous_X k i).mul ((f₀ : CubicForm k).2.pderiv (i := j))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i | i, rfl⟩
    · simpa using (isHomogeneous_X k i.castSucc).pow 3
    · simpa using ((isHomogeneous_X k i.castSucc).pow 2).mul (isHomogeneous_X k (3 : Fin 4))
  · rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg := supp_homog hp m (mem_support_iff.mp hm)
    simp only at hdeg
    have hc : monomial m (p.coeff m) = p.coeff m • (monomial m 1 : MvPolynomial (Fin 4) k) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hc]
    refine Submodule.smul_mem _ _ ?_
    have tm : ∀ i j, X i * pderiv j (f₀ : CubicForm k).1 ∈ T ⊔ W := fun i j =>
      Submodule.mem_sup_left (Submodule.subset_span ⟨(i, j), rfl⟩)
    -- a monomial `e + e_i`
    have split : ∀ e : Fin 4 →₀ ℕ, e ≤ m → e 0 + e 1 + e 2 + e 3 = 2 →
        ∃ i, (monomial m 1 : MvPolynomial (Fin 4) k) = X i * monomial e 1 := by
      intro e he hs
      have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
      obtain ⟨i, hi⟩ := exists_single_of_degree_one (m := m - e) (by
        simp only [Finsupp.tsub_apply]; omega)
      refine ⟨i, ?_⟩
      rw [mX, monomial_mul_monomial, ← hi, tsub_add_cancel_of_le he, one_mul]
    by_cases hTm : TMon m
    · rcases hTm with h | h | h | h
      · obtain ⟨i, hi⟩ := split (Finsupp.single 1 1 + Finsupp.single 2 1)
          (fun j => by fin_cases j <;> simp <;> omega) (by simp)
        rw [hi]; have := tm i 0; rw [d0] at this; simpa [mX, monomial_mul_monomial] using this
      · obtain ⟨i, hi⟩ := split (Finsupp.single 0 1 + Finsupp.single 2 1)
          (fun j => by fin_cases j <;> simp <;> omega) (by simp)
        rw [hi]; have := tm i 1; rw [d1] at this; simpa [mX, monomial_mul_monomial] using this
      · obtain ⟨i, hi⟩ := split (Finsupp.single 0 1 + Finsupp.single 1 1)
          (fun j => by fin_cases j <;> simp <;> omega) (by simp)
        rw [hi]; have := tm i 2; rw [d2] at this; simpa [mX, monomial_mul_monomial] using this
      · obtain ⟨i, hi⟩ := split (Finsupp.single 3 2)
          (fun j => by fin_cases j <;> simp <;> omega) (by simp)
        rw [hi]; have := Submodule.smul_mem _ (3 : k)⁻¹ (tm i 3); rw [d3] at this
        have e : (3 : k)⁻¹ • (X i * (3 * X 3 ^ 2) : MvPolynomial (Fin 4) k) =
            X i * monomial (Finsupp.single 3 2) 1 := by
          rw [← X_pow_eq_monomial, smul_eq_C_mul, h3]
          have : (C (3 : k)⁻¹ : MvPolynomial (Fin 4) k) * C 3 = 1 := by
            rw [← C_mul, inv_mul_cancel₀ three_ne_zero, C_1]
          linear_combination (X i * X 3 ^ 2) * this
        rwa [e] at this
    · -- one of the six monomials of `W`
      have wl : ∀ i : Fin 3, m = Finsupp.single i.castSucc 3 →
          (monomial m 1 : MvPolynomial (Fin 4) k) ∈ T ⊔ W := fun i hi =>
        Submodule.mem_sup_right (Submodule.subset_span ⟨.inl i, by
          rw [hi, ← X_pow_eq_monomial]; rfl⟩)
      have wr : ∀ i : Fin 3, m = Finsupp.single i.castSucc 2 + Finsupp.single 3 1 →
          (monomial m 1 : MvPolynomial (Fin 4) k) ∈ T ⊔ W := fun i hi =>
        Submodule.mem_sup_right (Submodule.subset_span ⟨.inr i, by
          rw [hi]; simp only [Sum.elim_inr, mX, monomial_pow, monomial_mul_monomial]; simp⟩)
      unfold TMon at hTm
      push Not at hTm
      obtain ⟨n1, n2, n3, n4⟩ := hTm
      by_cases z3 : m 3 = 0
      · by_cases z0 : m 0 = 3
        · exact wl 0 (by ext j; fin_cases j <;> simp <;> omega)
        · by_cases z1 : m 1 = 3
          · exact wl 1 (by ext j; fin_cases j <;> simp <;> omega)
          · exact wl 2 (by ext j; fin_cases j <;> simp <;> omega)
      · by_cases z0 : m 0 = 2
        · exact wr 0 (by ext j; fin_cases j <;> simp <;> omega)
        · by_cases z1 : m 1 = 2
          · exact wr 1 (by ext j; fin_cases j <;> simp <;> omega)
          · exact wr 2 (by ext j; fin_cases j <;> simp <;> omega)

end CubicGIT
