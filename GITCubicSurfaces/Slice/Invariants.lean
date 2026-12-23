import GITCubicSurfaces.Defs.Slice

/-!
# The ring of invariants of `H` on the slice

Blueprint M7.13 to M7.16 (article Theorem `local`, algebraic part): `k[W]^H = k[A, B, E₁, E₂]` is a
polynomial ring, and the discriminant identity. No project axiom is used.

The proof that the four invariants generate restricts an invariant polynomial to `v₂ = 0` and then
to `v₁ = v₂ = 0`, where the invariants are visible on monomials, and divides by `A` and by the
restriction of `E₁`.
-/

open MvPolynomial

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- Discriminant identity. -/
theorem thmC_disc : ∏ i : Fin 3, (4 * X (.inr i) ^ 3 + 27 * X (.inl i) ^ 2) =
    64 * invGen k 0 ^ 3 + 432 * invGen k 2 + 2916 * invGen k 3 + 19683 * invGen k 1 ^ 2 := by
  simp [invGen, Fin.prod_univ_three]; ring

namespace Inv

/-- Exponents of monomials on the slice. -/
abbrev Exp := Fin 3 ⊕ Fin 3 →₀ ℕ

/-- All monomials of `p` satisfy `P`. -/
def OnS (P : Exp → Prop) (p : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Prop := ∀ m, p.coeff m ≠ 0 → P m

lemma OnS.mono {P Q : Exp → Prop} {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} (h : OnS P p)
    (hPQ : ∀ m, P m → Q m) : OnS Q p := fun m hm => hPQ m (h m hm)

lemma OnS.add {P : Exp → Prop} {p q : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hp : OnS P p) (hq : OnS P q) :
    OnS P (p + q) := fun m hm => by
  by_cases h : p.coeff m = 0
  · refine hq m fun h' => hm ?_
    rw [AddMonoidAlgebra.coeff_add, add_apply, h, h', add_zero]
  · exact hp m h

lemma OnS.sub {P : Exp → Prop} {p q : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hp : OnS P p) (hq : OnS P q) :
    OnS P (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add fun m hm => hq m fun h => hm (by simp [h])

lemma OnS.mul {P Q R : Exp → Prop} {p q : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hp : OnS P p)
    (hq : OnS Q q) (h : ∀ a b, P a → Q b → R (a + b)) : OnS R (p * q) := fun m hm => by
  classical
  rw [coeff_mul] at hm
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  exact h _ _ (hp _ (left_ne_zero_of_mul hne)) (hq _ (right_ne_zero_of_mul hne))

lemma onS_monomial {P : Exp → Prop} {m : Exp} (c : k) (h : P m) : OnS P (monomial m c) := fun n hn => by
  classical
  rw [coeff_monomial] at hn
  by_cases e : n = m
  · rwa [e]
  · exact absurd (ite_eq_right e) hn

/-- The weight of the pair `(u_i, v_i)`. -/
def wt (m : Exp) (i : Fin 3) : ℕ := 3 * m (.inl i) + 2 * m (.inr i)

/-- `T`-invariant monomials of weight at most `N`. -/
def TI (N : ℕ) (m : Exp) : Prop := wt m 0 = wt m 1 ∧ wt m 1 = wt m 2 ∧ wt m 0 ≤ N

lemma TI.add {a b : ℕ} {m n : Exp} (hm : TI a m) (hn : TI b n) : TI (a + b) (m + n) := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨h4, h5, h6⟩ := hn
  simp only [TI, wt, add_apply] at *
  omega

lemma OnS.tmul {a b : ℕ} {p q : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hp : OnS (TI a) p)
    (hq : OnS (TI b) q) : OnS (TI (a + b)) (p * q) := hp.mul hq fun _ _ => TI.add

lemma onS_C (c : k) : OnS (TI 0) (C c : MvPolynomial (Fin 3 ⊕ Fin 3) k) :=
  onS_monomial c (by simp [TI, wt])

lemma OnS.tpow {a : ℕ} {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hp : OnS (TI a) p) (n : ℕ) :
    OnS (TI (n * a)) (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1]; exact onS_C 1
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.tmul hp

/-! ### Killing a variable -/

/-- Set `v_j = 0`. -/
noncomputable def kill (j : Fin 3) : MvPolynomial (Fin 3 ⊕ Fin 3) k →ₐ[k] MvPolynomial (Fin 3 ⊕ Fin 3) k :=
  aeval fun x => if x = .inr j then 0 else X x

lemma coeff_kill (j : Fin 3) (p : MvPolynomial (Fin 3 ⊕ Fin 3) k) (m : Exp) :
    (kill j p).coeff m = if m (.inr j) = 0 then p.coeff m else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    have h : kill j (monomial n c) = if n (.inr j) = 0 then monomial n c else 0 := by
      rw [kill, aeval_monomial, algebraMap_eq, Finsupp.prod]
      split_ifs with h0
      · rw [monomial_eq, Finsupp.prod]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [ite_eq_right]
        rintro rfl
        exact Finsupp.mem_support_iff.mp hx h0
      · rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h0), mul_zero]
        rw [ite_eq_left rfl, zero_pow h0]
    rw [h]
    by_cases e : m = n
    · subst e; split_ifs <;> simp
    · split_ifs <;> simp [coeff_monomial, e]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, AddMonoidAlgebra.coeff_add, add_apply]
    split_ifs <;> simp

lemma OnS.kill {P : Exp → Prop} {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} (h : OnS P p) (j : Fin 3) :
    OnS (fun m => P m ∧ m (.inr j) = 0) (kill j p) := fun m hm => by
  rw [coeff_kill] at hm
  by_cases h0 : m (.inr j) = 0
  · rw [ite_eq_left h0] at hm; exact ⟨h m hm, h0⟩
  · exact absurd (ite_eq_right h0) hm

lemma onS_of_kill {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} {j : Fin 3} (h : Inv.kill j p = 0) :
    OnS (fun m => m (.inr j) ≠ 0) p := fun m hm h0 => hm (by
  have := coeff_kill j p m
  rw [h, ite_eq_left h0] at this
  simpa using this.symm)

/-- Exact division by a monomial. -/
lemma exists_quotient (e : Exp) {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} (h : OnS (fun m => e ≤ m) p) :
    ∃ q, p = monomial e 1 * q ∧ ∀ m, q.coeff m = p.coeff (e + m) := by
  classical
  refine ⟨p.divMonomial e, ?_, fun m => coeff_divMonomial _ _ _⟩
  ext m
  rw [coeff_monomial_mul']
  split_ifs with hm
  · rw [one_mul, coeff_divMonomial, add_tsub_cancel_of_le hm]
  · by_contra hne; exact hm (h m hne)

/-! ### Permutations -/

lemma coeff_perm {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} {σ : Equiv.Perm (Fin 3)}
    (h : rename (Sum.map σ σ) p = p) (m : Exp) (hm : p.coeff m ≠ 0) :
    ∃ n : Exp, p.coeff n ≠ 0 ∧ ∀ i, n (.inl (σ i)) = m (.inl i) ∧ n (.inr (σ i)) = m (.inr i) := by
  have hinj : Function.Injective (Sum.map σ σ) := Sum.map_injective.mpr ⟨σ.injective, σ.injective⟩
  refine ⟨m.mapDomain (Sum.map σ σ), ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [← h, coeff_rename_mapDomain _ hinj]; exact hm
  · exact Finsupp.mapDomain_apply_of_injective hinj m (.inl i)
  · exact Finsupp.mapDomain_apply_of_injective hinj m (.inr i)

lemma rename_kill {σ : Equiv.Perm (Fin 3)} {j : Fin 3} (hσ : σ j = j)
    (p : MvPolynomial (Fin 3 ⊕ Fin 3) k) :
    rename (Sum.map σ σ) (kill j p) = kill j (rename (Sum.map σ σ) p) := by
  have : (rename (Sum.map σ σ)).comp (kill j) = (kill (k := k) j).comp (rename (Sum.map σ σ)) := by
    apply MvPolynomial.algHom_ext
    rintro (i | i)
    · simp [kill]
    · have : σ i = j ↔ i = j := by rw [← hσ, σ.injective.eq_iff, hσ]
      by_cases h : i = j
      · subst h; simp [kill, hσ]
      · simp [kill, this, h]
  exact DFunLike.congr_fun this p

/-! ### The four generators -/

variable (k) in
/-- The algebra generated by `A, B, E₁, E₂`. -/
noncomputable abbrev S : Subalgebra k (MvPolynomial (Fin 3 ⊕ Fin 3) k) :=
  Algebra.adjoin k (Set.range (invGen k))

lemma gen_mem (i : Fin 4) : invGen k i ∈ S k := Algebra.subset_adjoin ⟨i, rfl⟩

lemma perm_cases (σ : Equiv.Perm (Fin 3)) : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
    (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
    (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  revert σ; decide

lemma gen_tact (b : Fin 3 → k) (hb : ∏ i, b i = 1) (s : Fin 3 ⊕ Fin 3 → k) (i : Fin 4) :
    eval (tact b s) (invGen k i) = eval s (invGen k i) := by
  rw [Fin.prod_univ_three] at hb
  have key : ∀ (n : ℕ) (x : k), (b 0 * b 1 * b 2) ^ n * x = x := fun n x => by
    rw [hb, one_pow, one_mul]
  fin_cases i
  · rw [← key 2 (eval s _)]; simp [invGen, tact]; ring
  · rw [← key 3 (eval s _)]; simp [invGen, tact]; ring
  · rw [← key 6 (eval s _)]; simp [invGen, tact]; ring
  · rw [← key 6 (eval s _)]; simp [invGen, tact]; ring

lemma gen_pact (σ : Equiv.Perm (Fin 3)) (s : Fin 3 ⊕ Fin 3 → k) (i : Fin 4) :
    eval (pact σ s) (invGen k i) = eval s (invGen k i) := by
  rcases perm_cases σ.symm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
  fin_cases i <;> simp [invGen, pact, h0, h1, h2] <;> first | ring1 | (left; ring1)

lemma hInvariant_of_mem {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hp : p ∈ S k) : HInvariant p := by
  intro σ a ha s
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [sliceAct_eq', gen_pact, gen_tact a ha]
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

lemma HInvariant.perm [Infinite k] {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hp : HInvariant p)
    (σ : Equiv.Perm (Fin 3)) : rename (Sum.map σ σ) p = p := by
  apply MvPolynomial.funext
  intro s
  rw [eval_rename, ← hp σ.symm (fun _ => 1) (by simp) s]
  congr 2
  funext x; rcases x with i | i <;> simp [sliceAct]

lemma HInvariant.onS [CharZero k] {p : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hp : HInvariant p) :
    ∃ N, OnS (TI N) p := by
  classical
  have key : ∀ b : Fin 3 → k, ∏ i, b i = 1 → ∀ m, p.coeff m ≠ 0 → ∏ i, b i ^ wt m i = 1 := by
    intro b hb m hm
    let φ : MvPolynomial (Fin 3 ⊕ Fin 3) k →ₐ[k] MvPolynomial (Fin 3 ⊕ Fin 3) k :=
      aeval (Sum.elim (fun i => C (b i ^ 3) * X (.inl i)) (fun i => C (b i ^ 2) * X (.inr i)))
    have hφ : φ p = p := by
      apply MvPolynomial.funext
      intro s
      rw [← hp 1 b hb s, ← tact_eq_sliceAct]
      have : (eval s).comp φ.toRingHom = eval (tact b s) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [φ]
        · rintro (i | i) <;> simp [φ, tact]
      exact DFunLike.congr_fun this p
    have hcoeff : ∀ (q : MvPolynomial (Fin 3 ⊕ Fin 3) k) m,
        (φ q).coeff m = (∏ i, b i ^ wt m i) * q.coeff m := by
      intro q m
      induction q using MvPolynomial.induction_on' with
      | monomial n c =>
        have : φ (monomial n c) = monomial n ((∏ i, b i ^ wt n i) * c) := by
          simp only [φ, aeval_monomial, algebraMap_eq]
          rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
          simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, mul_pow,
            Finset.prod_mul_distrib, wt, pow_add, pow_mul, map_mul, map_prod, map_pow]
          ring
        rw [this, coeff_monomial, coeff_monomial]
        by_cases e : m = n
        · rw [ite_eq_left e, ite_eq_left e, e]
        · rw [ite_eq_right e, ite_eq_right e, mul_zero]
      | add q r hq hr =>
        rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hq, hr, AddMonoidAlgebra.coeff_add,
          add_apply, mul_add]
    have := hcoeff p m
    rw [hφ] at this
    exact mul_right_cancel₀ hm (by rw [← this, one_mul])
  have two : ∀ a b : ℕ, (2 : k) ^ a = 2 ^ b → a = b := fun a b h =>
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  refine ⟨p.support.sup fun m => wt m 0, fun m hm => ⟨?_, ?_, ?_⟩⟩
  · have := key ![2, 2⁻¹, 1] (by simp [Fin.prod_univ_three]) m hm
    simp only [Fin.prod_univ_three, Matrix.cons_val, one_pow, mul_one, inv_pow] at this
    exact two _ _ (by field_simp at this; exact this)
  · have := key ![1, 2, 2⁻¹] (by simp [Fin.prod_univ_three]) m hm
    simp only [Fin.prod_univ_three, Matrix.cons_val, one_pow, one_mul, inv_pow] at this
    exact two _ _ (by field_simp at this; exact this)
  · exact Finset.le_sup (f := fun m => wt m 0) (mem_support_iff.mpr hm)

/-! ### Generation -/

lemma mX (x : Fin 3 ⊕ Fin 3) : (X x : MvPolynomial (Fin 3 ⊕ Fin 3) k) = monomial (Finsupp.single x 1) 1 :=
  rfl

lemma onS_A : OnS (TI 2) (invGen k 0) := by
  simp only [invGen, Matrix.cons_val, mX, monomial_mul_monomial]
  exact onS_monomial _ (by simp [TI, wt])

lemma onS_B : OnS (TI 3) (invGen k 1) := by
  simp only [invGen, Matrix.cons_val, mX, monomial_mul_monomial]
  exact onS_monomial _ (by simp [TI, wt])

lemma onS_E₁ : OnS (TI 6) (invGen k 2) := by
  simp only [invGen, Matrix.cons_val, mX, monomial_mul_monomial, monomial_pow]
  exact ((onS_monomial _ (by simp [TI, wt])).add (onS_monomial _ (by simp [TI, wt]))).add
    (onS_monomial _ (by simp [TI, wt]))

lemma onS_E₂ : OnS (TI 6) (invGen k 3) := by
  simp only [invGen, Matrix.cons_val, mX, monomial_mul_monomial, monomial_pow]
  exact ((onS_monomial _ (by simp [TI, wt])).add (onS_monomial _ (by simp [TI, wt]))).add
    (onS_monomial _ (by simp [TI, wt]))

/-- Generation on `v₁ = v₂ = 0`. -/
lemma step₃ (N : ℕ) (p : MvPolynomial (Fin 3 ⊕ Fin 3) k)
    (hp : OnS (fun m => (TI N m ∧ m (.inr 2) = 0) ∧ m (.inr 1) = 0) p) :
    ∃ q ∈ S k, OnS (TI N) q ∧ kill 1 (kill 2 q) = p := by
  have add : ∀ a b : MvPolynomial (Fin 3 ⊕ Fin 3) k,
      (∃ q ∈ S k, OnS (TI N) q ∧ kill 1 (kill 2 q) = a) →
      (∃ q ∈ S k, OnS (TI N) q ∧ kill 1 (kill 2 q) = b) →
      ∃ q ∈ S k, OnS (TI N) q ∧ kill 1 (kill 2 q) = a + b := by
    rintro a b ⟨q, h1, h2, h3⟩ ⟨q', h1', h2', h3'⟩
    exact ⟨q + q', add_mem h1 h1', h2.add h2', by rw [map_add, map_add, h3, h3']⟩
  rw [p.as_sum]
  refine Finset.sum_induction _ _ add ⟨0, zero_mem _, fun m hm => absurd (by simp) hm, by simp⟩ ?_
  intro m hm
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp m (mem_support_iff.mp hm)
  simp only [wt] at h1 h2 h3
  obtain ⟨l, hl⟩ : ∃ l, m (.inr 0) = 3 * l := ⟨m (.inr 0) / 3, by omega⟩
  have e1 : m (.inl 1) = m (.inl 0) + 2 * l := by omega
  have e2 : m (.inl 2) = m (.inl 0) + 2 * l := by omega
  refine ⟨C (p.coeff m) * invGen k 1 ^ m (.inl 0) * invGen k 3 ^ l, ?_, ?_, ?_⟩
  · exact mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (gen_mem 1) _))
      (pow_mem (gen_mem 3) _)
  · refine ((((onS_C _).tmul (onS_B.tpow _)).tmul (onS_E₂.tpow _))).mono ?_
    rintro n ⟨n1, n2, n3⟩
    exact ⟨n1, n2, by omega⟩
  · have k1 : kill 1 (kill 2 (invGen k 1)) = X (.inl 0) * X (.inl 1) * X (.inl 2) := by
      simp [invGen, kill]
    have k3 : kill 1 (kill 2 (invGen k 3)) = X (.inr 0) ^ 3 * X (.inl 1) ^ 2 * X (.inl 2) ^ 2 := by
      simp [invGen, kill]
    have kC : ∀ c : k, kill 1 (kill 2 (C c)) = C c := fun c => by simp [kill, algHom_C]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, k1, k3, kC,
      monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, Fin.prod_univ_three,
      Fin.prod_univ_three, h4, h5, hl, e1, e2]
    ring

/-- Generation on `v₂ = 0`. -/
lemma step₂ [CharZero k] (N : ℕ) : ∀ p : MvPolynomial (Fin 3 ⊕ Fin 3) k,
    OnS (fun m => TI N m ∧ m (.inr 2) = 0) p →
    rename (Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1)) p = p →
    ∃ q ∈ S k, OnS (TI N) q ∧ kill 2 q = p := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hp hsym
  obtain ⟨q₃, hq₃, hT₃, h₃⟩ := step₃ N (kill 1 p) (hp.kill 1)
  set r := p - kill 2 q₃ with hr
  have hrT : OnS (fun m => TI N m ∧ m (.inr 2) = 0) r := hp.sub (hT₃.kill 2)
  have hr1 : OnS (fun m => m (.inr 1) ≠ 0) r := onS_of_kill (by rw [hr, map_sub, h₃, sub_self])
  have hrs : rename (Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1)) r = r := by
    rw [hr, map_sub, hsym, rename_kill (by decide), HInvariant.perm (hInvariant_of_mem hq₃)]
  have hr0 : OnS (fun m => m (.inr 0) ≠ 0) r := fun m hm => by
    obtain ⟨n, hn, hnm⟩ := coeff_perm hrs m hm
    have h1 := hr1 n hn
    rw [← (hnm 0).2, Equiv.swap_apply_left]; exact h1
  let e : Exp := Finsupp.single (.inl 2) 2 + Finsupp.single (.inr 0) 3 + Finsupp.single (.inr 1) 3
  have he : OnS (fun m => e ≤ m ∧ 6 ≤ N) r := fun m hm => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hrT m hm
    have h5 := hr1 m hm
    have h6 := hr0 m hm
    simp only [wt] at h1 h2 h3 h5 h6
    refine ⟨fun x => ?_, by omega⟩
    rcases x with x | x <;> fin_cases x <;> simp [e] <;> omega
  by_cases h0 : r = 0
  · exact ⟨q₃, hq₃, hT₃, (sub_eq_zero.mp h0).symm⟩
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hN : 6 ≤ N := (he m₀ hm₀).2
  obtain ⟨r', hrr', hr'⟩ := exists_quotient e (he.mono fun _ h => h.1)
  have hr'T : OnS (fun m => TI (N - 6) m ∧ m (.inr 2) = 0) r' := fun m hm => by
    rw [hr'] at hm
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hrT _ hm
    simp [TI, wt, e] at h1 h2 h3 h4 ⊢
    omega
  have hr's : rename (Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1)) r' = r' := by
    have h1 : rename (Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1)) (monomial e (1 : k)) = monomial e 1 := by
      have hE : e.mapDomain (Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1)) = e := by
        simp only [e, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Sum.map_inl, Sum.map_inr,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
        exact add_right_comm _ _ _
      rw [rename_monomial, hE]
    have h2 := hrs
    rw [hrr', map_mul, h1] at h2
    exact mul_left_cancel₀ (by simp) h2
  obtain ⟨q', hq', hT', h'⟩ := ih (N - 6) (by omega) r' hr'T hr's
  refine ⟨q₃ + invGen k 2 * q', add_mem hq₃ (mul_mem (gen_mem 2) hq'),
    hT₃.add ((onS_E₁.tmul hT').mono fun n hn => ⟨hn.1, hn.2.1, by have := hn.2.2; omega⟩), ?_⟩
  have k2 : kill 2 (invGen k 2) = monomial e 1 := by
    have : kill 2 (invGen k 2) = X (.inl 2) ^ 2 * X (.inr 0) ^ 3 * X (.inr 1) ^ 3 := by
      simp [invGen, kill]; ring
    rw [this]
    simp only [mX, monomial_pow, monomial_mul_monomial]
    simp [e]
  rw [map_add, map_mul, k2, h', ← hrr', hr]; ring

/-- Generation. -/
lemma step₁ [CharZero k] (N : ℕ) : ∀ p : MvPolynomial (Fin 3 ⊕ Fin 3) k, OnS (TI N) p →
    (∀ σ : Equiv.Perm (Fin 3), rename (Sum.map σ σ) p = p) → p ∈ S k := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hp hsym
  obtain ⟨q, hq, hT, h⟩ := step₂ N (kill 2 p) (hp.kill 2) (by
    rw [rename_kill (by decide), hsym])
  set r := p - q with hr
  have hrT : OnS (TI N) r := hp.sub hT
  have hrs : ∀ σ : Equiv.Perm (Fin 3), rename (Sum.map σ σ) r = r := fun σ => by
    rw [hr, map_sub, hsym, HInvariant.perm (hInvariant_of_mem hq)]
  have hr2 : OnS (fun m => m (.inr 2) ≠ 0) r := onS_of_kill (by rw [hr, map_sub, h, sub_self])
  have hrall : ∀ i, OnS (fun m => m (.inr i) ≠ 0) r := fun i m hm => by
    obtain ⟨n, hn, hnm⟩ := coeff_perm (hrs (Equiv.swap i 2)) m hm
    have h1 := hr2 n hn
    rw [← (hnm i).2, Equiv.swap_apply_left]; exact h1
  let e : Exp := Finsupp.single (.inr 0) 1 + Finsupp.single (.inr 1) 1 + Finsupp.single (.inr 2) 1
  have he : OnS (fun m => e ≤ m ∧ 2 ≤ N) r := fun m hm => by
    have h0 := hrall 0 m hm
    have h1 := hrall 1 m hm
    have h2 := hrall 2 m hm
    have h3 := (hrT m hm).2.2
    simp only [wt] at h3
    refine ⟨fun x => ?_, by omega⟩
    rcases x with x | x <;> fin_cases x <;> simp [e] <;> omega
  have hpr : p = q + r := by rw [hr]; ring
  by_cases h0 : r = 0
  · rw [hpr, h0, add_zero]; exact hq
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hN : 2 ≤ N := (he m₀ hm₀).2
  obtain ⟨r', hrr', hr'⟩ := exists_quotient e (he.mono fun _ h => h.1)
  have kA : invGen k 0 = monomial e 1 := by
    simp only [invGen, Matrix.cons_val, mX, monomial_mul_monomial]
    simp [e]
  have hr'T : OnS (TI (N - 2)) r' := fun m hm => by
    rw [hr'] at hm
    obtain ⟨h1, h2, h3⟩ := hrT _ hm
    simp [TI, wt, e] at h1 h2 h3 ⊢
    omega
  have hr's : ∀ σ : Equiv.Perm (Fin 3), rename (Sum.map σ σ) r' = r' := fun σ => by
    have h2 := hrs σ
    rw [hrr', map_mul, ← kA, HInvariant.perm (hInvariant_of_mem (gen_mem 0))] at h2
    exact mul_left_cancel₀ (by rw [kA]; simp) h2
  rw [hpr, hrr', ← kA]
  exact add_mem hq (mul_mem (gen_mem 0) (ih (N - 2) (by omega) r' hr'T hr's))

/-! ### Algebraic independence -/

lemma exists_cubic_roots [IsAlgClosed k] (a b c : k) : ∃ x y z : k, x + y + z = a ∧
    x * y + x * z + y * z = b ∧ x * y * z = c := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X -
      Polynomial.C c) (by
        have : (Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X -
          Polynomial.C c : Polynomial k).degree = 3 := by compute_degree!
        rw [this]; decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 - Polynomial.C (a - x) * Polynomial.X + Polynomial.C (b - x * (a - x))) (by
        have : (Polynomial.X ^ 2 - Polynomial.C (a - x) * Polynomial.X +
          Polynomial.C (b - x * (a - x)) : Polynomial k).degree = 2 := by compute_degree!
        rw [this]; decide)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx hy
  exact ⟨x, y, a - x - y, by ring, by linear_combination -hy, by linear_combination -x * hy + hx⟩

/-- The four invariants take all values with `B ≠ 0`. -/
lemma exists_values [IsAlgClosed k] (α β e₁ e₂ : k) (hβ : β ≠ 0) :
    ∃ s : Fin 3 ⊕ Fin 3 → k, ∀ i, eval s (invGen k i) = ![α, β, e₁, e₂] i := by
  obtain ⟨x, y, z, h1, h2, h3⟩ := exists_cubic_roots (e₂ / β ^ 2) (e₁ / β ^ 2) (α ^ 3 / β ^ 2)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 * x) three_pos
  obtain ⟨v₁, hv₁⟩ := IsAlgClosed.exists_pow_nat_eq y three_pos
  obtain ⟨v₂, hv₂⟩ := IsAlgClosed.exists_pow_nat_eq z three_pos
  have hp : (w * v₁ * v₂) ^ 3 = α ^ 3 := by
    rw [mul_pow, mul_pow, hw, hv₁, hv₂]
    field_simp at h3; linear_combination h3
  obtain ⟨v₀, hv₀, hA⟩ : ∃ v₀, v₀ ^ 3 = β ^ 2 * x ∧ v₀ * v₁ * v₂ = α := by
    by_cases h0 : w * v₁ * v₂ = 0
    · refine ⟨w, hw, ?_⟩
      rw [h0, zero_pow three_ne_zero] at hp
      rw [h0]; exact (pow_eq_zero_iff three_ne_zero |>.mp hp.symm).symm
    · refine ⟨w * (α / (w * v₁ * v₂)), ?_, ?_⟩
      · rw [mul_pow, div_pow, ← hp, div_self (pow_ne_zero 3 h0), mul_one, hw]
      · rw [show w * (α / (w * v₁ * v₂)) * v₁ * v₂ = α / (w * v₁ * v₂) * (w * v₁ * v₂) by ring,
          div_mul_cancel₀ _ h0]
  have hb2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  rw [eq_div_iff hb2] at h1 h2
  refine ⟨Sum.elim ![β, 1, 1] ![v₀, v₁, v₂], fun i => ?_⟩
  fin_cases i
  · simpa [invGen] using hA
  · simp [invGen]
  · simp [invGen, hv₀, hv₁, hv₂]; linear_combination h2
  · simp [invGen, hv₀, hv₁, hv₂]; linear_combination h1

end Inv

/-- Theorem `local`, algebraic part: `k[W]^H = k[A,B,E₁,E₂]` is a polynomial ring. -/
theorem thmC_invariants [IsAlgClosed k] [CharZero k] :
    AlgebraicIndependent k (invGen k) ∧
    ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant P ↔ P ∈ Algebra.adjoin k (Set.range (invGen k)) := by
  constructor
  · rw [algebraicIndependent_iff]
    intro p hp
    have h : p * X 1 = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x 1 = 0
      · rw [hx, mul_zero]
      · obtain ⟨s, hs⟩ := Inv.exists_values (x 0) (x 1) (x 2) (x 3) hx
        have h1 : (eval s).comp (aeval (invGen k) : MvPolynomial (Fin 4) k →ₐ[k] _).toRingHom =
            eval x := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp
          · intro i
            have := hs i
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X]
            rw [this]; fin_cases i <;> rfl
        have h2 := DFunLike.congr_fun h1 p
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hp, map_zero] at h2
        rw [← h2, zero_mul]
    exact (mul_eq_zero.mp h).resolve_right (X_ne_zero 1)
  · intro P
    refine ⟨fun hP => ?_, Inv.hInvariant_of_mem⟩
    obtain ⟨N, hN⟩ := Inv.HInvariant.onS hP
    exact Inv.step₁ N P hN (Inv.HInvariant.perm hP)

end CubicGIT
