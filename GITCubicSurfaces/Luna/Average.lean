import GITCubicSurfaces.Luna.PointsB

/-!
# Invariant functions near the origin of the slice

Statement `(*)` in the proof of Thm. `explicitslice`: every `H`-stable open neighbourhood of `0` in `W`
contains `{θ ≠ 0}` for an invariant `θ` with `θ(0) ≠ 0`. The article cites MFK, Cor. 1.2.
-/

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- The open subset of `W` where some element of `E` is not zero. -/
def openSet (E : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k)) : Set (Fin 3 ⊕ Fin 3 → k) := {s | ∃ Q ∈ E, eval s Q ≠ 0}

/-- The exponent of `a_i` in the weight of a monomial. -/
def wte (m : Fin 3 ⊕ Fin 3 →₀ ℕ) (i : Fin 3) : ℕ := 3 * m (.inl i) + 2 * m (.inr i)

lemma mon_tact (m : Fin 3 ⊕ Fin 3 →₀ ℕ) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) :
    ∏ x, tact a s x ^ m x = (∏ i, a i ^ wte m i) * ∏ x, s x ^ m x := by
  simp only [Fintype.prod_sum_type, tact, Sum.elim_inl, Sum.elim_inr, wte, mul_pow, pow_add, pow_mul,
    Finset.prod_mul_distrib]
  ring

section
variable [CharZero k]

/-- The part of trivial weight of a polynomial. -/
noncomputable def triv (Q : MvPolynomial (Fin 3 ⊕ Fin 3) k) : MvPolynomial (Fin 3 ⊕ Fin 3) k :=
  letI := Classical.decPred fun m : Fin 3 ⊕ Fin 3 →₀ ℕ => wte m 0 = wte m 2 ∧ wte m 1 = wte m 2
  ∑ m ∈ Q.support.filter (fun m => wte m 0 = wte m 2 ∧ wte m 1 = wte m 2), monomial m (Q.coeff m)

lemma eval_triv (Q : MvPolynomial (Fin 3 ⊕ Fin 3) k) (s : Fin 3 ⊕ Fin 3 → k) : eval s (triv Q) =
    letI := Classical.decPred fun m : Fin 3 ⊕ Fin 3 →₀ ℕ => wte m 0 = wte m 2 ∧ wte m 1 = wte m 2
    ∑ m ∈ Q.support, if wte m 0 = wte m 2 ∧ wte m 1 = wte m 2 then Q.coeff m * ∏ x, s x ^ m x else 0 := by
  classical
  rw [triv, map_sum, Finset.sum_filter]
  refine Finset.sum_congr (by congr) fun m _ => ?_
  split_ifs
  · rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  · rfl

lemma triv_tact (Q : MvPolynomial (Fin 3 ⊕ Fin 3) k) (a : Fin 3 → k) (ha : ∏ i, a i = 1)
    (s : Fin 3 ⊕ Fin 3 → k) : eval (tact a s) (triv Q) = eval s (triv Q) := by
  classical
  rw [eval_triv, eval_triv]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [mon_tact, Fin.prod_univ_three (fun i => a i ^ wte m i), h.1, h.2, ← mul_pow, ← mul_pow,
      ← Fin.prod_univ_three, ha, one_pow, one_mul]
  · rfl

lemma triv_zero (Q : MvPolynomial (Fin 3 ⊕ Fin 3) k) : eval 0 (triv Q) = eval 0 Q := by
  classical
  rw [eval_triv, eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rfl
  · have : ∃ x, m x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h ⟨by simp [wte, hc], by simp [wte, hc]⟩
    obtain ⟨x, hx⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx]), mul_zero]

/-- Translation by powers of one torus element. -/
def tp (n : ℕ) : Fin 3 → k := fun i => (τ₀ k).1.2 i ^ n

lemma tp_prod (n : ℕ) : ∏ i, tp (k := k) n i = 1 := by
  simp only [tp]; rw [Finset.prod_pow, (τ₀ k).2.2, one_pow]

/-- The part of trivial weight vanishes where all translates vanish. -/
lemma triv_vanish (Q : MvPolynomial (Fin 3 ⊕ Fin 3) k) (s : Fin 3 ⊕ Fin 3 → k)
    (h : ∀ a : Fin 3 → k, ∏ i, a i = 1 → eval (tact a s) Q = 0) : eval s (triv Q) = 0 := by
  classical
  let l : (Fin 3 ⊕ Fin 3 →₀ ℕ) → k := fun m => ∏ i, (τ₀ k).1.2 i ^ wte m i
  obtain ⟨p, hp1, hp⟩ := exists_sep (Q.support.image l)
  have hl : ∀ m, l m = 1 → wte m 0 = wte m 2 ∧ wte m 1 = wte m 2 := by
    intro m hm
    have h1 : ch (0, fun i => (wte m i : ℤ)) (τ₀ k) = 1 := by
      rw [ch, zpow_zero, one_mul]
      refine Eq.trans ?_ hm
      exact Finset.prod_congr rfl fun i _ => zpow_natCast _ _
    have h2 := triv_of_ch h1
    simp only [trivWt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero, sub_eq_zero] at h2
    exact ⟨by exact_mod_cast h2.2.1, by exact_mod_cast h2.2.2⟩
  have hl' : ∀ m, wte m 0 = wte m 2 ∧ wte m 1 = wte m 2 → l m = 1 := by
    rintro m ⟨h0, h1⟩
    change ∏ i, _ = _
    rw [Fin.prod_univ_three, h0, h1, ← mul_pow, ← mul_pow, ← Fin.prod_univ_three, (τ₀ k).2.2, one_pow]
  have key : ∀ q : Polynomial k, ∑ m ∈ Q.support, q.eval (l m) * (Q.coeff m * ∏ x, s x ^ m x) = 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simp only [Polynomial.eval_add, add_mul, Finset.sum_add_distrib, hq, hr, add_zero]
    | monomial n c =>
      have h1 := h (tp n) (tp_prod n)
      rw [eval_eq'] at h1
      rw [← mul_zero c, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mon_tact, Polynomial.eval_monomial]
      have : ∏ i, tp (k := k) n i ^ wte m i = l m ^ n := by
        change _ = (∏ i, _) ^ n
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => by rw [tp, ← pow_mul, ← pow_mul, mul_comm]
      rw [this]; ring
  rw [eval_triv]
  refine Eq.trans ?_ (key p)
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with hw
  · rw [hl' m hw, hp1, one_mul]
  · rw [hp _ (Finset.mem_image_of_mem _ hm) fun h1 => hw (hl m h1), zero_mul]

/-- `(*)`: an `H`-stable open neighbourhood of `0` contains `{θ ≠ 0}` with `θ` invariant, `θ(0) ≠ 0`. -/
theorem exists_inv_nbhd (E : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k)) (h0 : (0 : Fin 3 ⊕ Fin 3 → k) ∈ openSet E)
    (hH : ∀ σ a, ∏ i, a i = 1 → ∀ s ∈ openSet E, sliceAct σ a s ∈ openSet E) :
    ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant θ ∧ eval 0 θ ≠ 0 ∧ ∀ s, eval s θ ≠ 0 → s ∈ openSet E := by
  classical
  obtain ⟨Q, hQE, hQ⟩ := h0
  let R : MvPolynomial (Fin 3 ⊕ Fin 3) k :=
    ∏ σ : Equiv.Perm (Fin 3), rename (Sum.map σ.symm σ.symm) (triv Q)
  have hR : ∀ s, eval s R = ∏ σ : Equiv.Perm (Fin 3), eval (pact σ s) (triv Q) := by
    intro s
    rw [map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [eval_rename]
    congr 1
  have hpt : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k),
      pact σ (tact a s) = tact (a ∘ σ.symm) (pact σ s) := by
    intro σ a s; funext x; rcases x with x | x <;> rfl
  have hpr : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), ∏ i, a i = 1 → ∏ i, (a ∘ σ.symm) i = 1 := by
    intro σ a ha; rw [← ha]; exact Equiv.prod_comp σ.symm a
  have hact : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k),
      sliceAct σ a s = pact σ (tact a s) := by
    intro σ a s; funext x; rcases x with x | x <;> rfl
  refine ⟨R, ?_, ?_, ?_⟩
  · intro σ a ha s
    rw [hR, hR, ← Equiv.prod_comp (Equiv.mulRight σ) (fun τ => eval (pact τ s) (triv Q))]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [hact, ← pact_mul, hpt, triv_tact _ _ (hpr _ _ ha)]; rfl
  · rw [hR]
    refine Finset.prod_ne_zero_iff.mpr fun σ _ => ?_
    have : pact σ (0 : Fin 3 ⊕ Fin 3 → k) = 0 := by funext x; rcases x with x | x <;> rfl
    rw [this, triv_zero]; exact hQ
  · intro s hs
    by_contra hcon
    refine hs ?_
    rw [hR]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) (triv_vanish _ _ fun a ha => ?_)
    by_contra hne
    have h1 : tact a (pact 1 s) ∈ openSet E := ⟨Q, hQE, hne⟩
    have ha' : ∀ i, a i ≠ 0 := fun i h => by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h] at ha; exact zero_ne_one ha
    have h2 := hH 1 a⁻¹ (by simp [ha]) _ h1
    apply hcon
    convert h2 using 1
    rw [hact]
    funext x; rcases x with x | x
    · change s _ = (a x)⁻¹ ^ 3 * (a x ^ 3 * s _)
      rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (ha' x))]; rfl
    · change s _ = (a x)⁻¹ ^ 2 * (a x ^ 2 * s _)
      rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (ha' x))]; rfl
end
end CubicGIT
