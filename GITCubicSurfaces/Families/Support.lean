import GITCubicSurfaces.OnePS.Limits

/-!
# Supports of polynomials and coordinate changes; zeros on a line

Tools for blueprint items M1.4 and M3.1. No project axiom is used.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- Every exponent vector in the support of `p` satisfies `P`. -/
def Supp (P : (Fin 4 →₀ ℕ) → Prop) (p : MvPolynomial (Fin 4) k) : Prop :=
  ∀ m, p.coeff m ≠ 0 → P m

lemma Supp.mono {P Q : (Fin 4 →₀ ℕ) → Prop} {p : MvPolynomial (Fin 4) k} (h : Supp P p)
    (hPQ : ∀ m, P m → Q m) : Supp Q p := fun m hm => hPQ m (h m hm)

lemma Supp.and {P Q : (Fin 4 →₀ ℕ) → Prop} {p : MvPolynomial (Fin 4) k} (h : Supp P p)
    (h' : Supp Q p) : Supp (fun m => P m ∧ Q m) p := fun m hm => ⟨h m hm, h' m hm⟩

lemma Supp.add {P : (Fin 4 →₀ ℕ) → Prop} {p q : MvPolynomial (Fin 4) k} (hp : Supp P p)
    (hq : Supp P q) : Supp P (p + q) := fun m hm => by
  by_cases h : p.coeff m = 0
  · refine hq m fun h' => hm ?_
    rw [AddMonoidAlgebra.coeff_add, add_apply, h, h', add_zero]
  · exact hp m h

lemma Supp.mul {P Q R : (Fin 4 →₀ ℕ) → Prop} {p q : MvPolynomial (Fin 4) k} (hp : Supp P p)
    (hq : Supp Q q) (h : ∀ a b, P a → Q b → R (a + b)) : Supp R (p * q) := fun m hm => by
  classical
  rw [coeff_mul] at hm
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  exact h _ _ (hp _ (left_ne_zero_of_mul hne)) (hq _ (right_ne_zero_of_mul hne))

lemma supp_X (i : Fin 4) : Supp (k := k) (fun m => m = Finsupp.single i 1) (X i) := fun m hm => by
  classical
  by_contra h
  exact hm (by rw [coeff_X, ite_eq_right_iff.mpr]; exact fun h' => absurd h' h)

lemma supp_C (c : k) : Supp (fun m => m = 0) (C c) := fun m hm => by
  classical
  by_contra h
  exact hm (by rw [coeff_C, ite_eq_right h])

lemma supp_homog {p : MvPolynomial (Fin 4) k} {n : ℕ} (hp : p.IsHomogeneous n) :
    Supp (fun m => m 0 + m 1 + m 2 + m 3 = n) p := fun m hm => by
  by_contra h
  refine hm (hp.coeff_eq_zero fun h' => h ?_)
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_four] at h'

/-- Polynomials not involving the variables in `T` are preserved by `subst g` when `g` sends the
other variables to combinations of the other variables. -/
lemma Supp.subst {T : Set (Fin 4)} {g : Matrix (Fin 4) (Fin 4) k} {p : MvPolynomial (Fin 4) k}
    (hp : Supp (fun m => ∀ i ∈ T, m i = 0) p) (hg : ∀ i ∈ T, ∀ j ∉ T, g i j = 0) :
    Supp (fun m => ∀ i ∈ T, m i = 0) (subst g p) := by
  have key : ∀ q : MvPolynomial (Fin 4) k,
      q ∈ supported k Tᶜ ↔ Supp (fun m => ∀ i ∈ T, m i = 0) q := by
    intro q
    rw [mem_supported]
    constructor
    · intro h m hm i hi
      by_contra hmi
      exact h ((mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hmi⟩) hi
    · intro h i hi hiT
      obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
      exact Finsupp.mem_support_iff.mp hmi (h m (mem_support_iff.mp hm) i hiT)
  rw [← key] at hp ⊢
  rw [supported_eq_adjoin_X] at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [subst_X]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ T
    · rw [hg i hi j hj, C_0, zero_mul]; exact Subalgebra.zero_mem _
    · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (X_mem_supported.mpr hi)
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

/-- The coefficient of `x_i^n` in a form of degree `n` is its value at the `i`-th unit vector. -/
lemma eval_single {σ : Type*} [Fintype σ] [DecidableEq σ] {p : MvPolynomial σ k} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : σ) :
    eval (Pi.single i 1) p = p.coeff (Finsupp.single i n) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single i n)]
  · rw [Finset.prod_eq_one, mul_one]
    intro j _
    by_cases h : j = i
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne h]
  · intro m hm hne
    have : ∃ j, j ≠ i ∧ m j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      have hs : m = Finsupp.single i (m i) := by
        ext j
        by_cases h : j = i
        · subst h; simp
        · rw [hall j h, Finsupp.single_eq_of_ne h]
      have hd : m.degree = n := by
        by_contra hd
        exact mem_support_iff.mp hm (hp.coeff_eq_zero hd)
      rw [hs, Finsupp.degree_single] at hd
      rw [hs, hd]
    obtain ⟨j, hj, hmj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Pi.single_eq_of_ne hj, zero_pow hmj]),
      mul_zero]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

/-- **Zeros on a line.** A form of positive degree has a nontrivial zero on the span of any two
vectors (blueprint M3.1). -/
lemma exists_zero_line [IsAlgClosed k] {σ : Type*} {F : MvPolynomial σ k} {n : ℕ}
    (hF : F.IsHomogeneous n) (hn : n ≠ 0) (a b : σ → k) :
    ∃ s t : k, (s ≠ 0 ∨ t ≠ 0) ∧ eval (s • a + t • b) F = 0 := by
  let φ : Polynomial k := aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) F
  let ψ : Polynomial k := aeval (fun i => Polynomial.X * Polynomial.C (a i) + Polynomial.C (b i)) F
  have ev : ∀ (G : σ → Polynomial k) (x : k),
      (aeval G F).eval x = eval (fun i => (G i).eval x) F := by
    intro G x
    have := MvPolynomial.hom_eval₂ F (algebraMap k (Polynomial k)) (Polynomial.evalRingHom x) G
    rw [aeval_def, ← Polynomial.coe_evalRingHom, this, eval, coe_eval₂Hom]
    congr 1; ext; simp
  have hφ : ∀ x, φ.eval x = eval ((1 : k) • a + x • b) F := fun x => by
    rw [ev]; congr 2; funext i
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  have hψ : ∀ x, ψ.eval x = eval (x • a + (1 : k) • b) F := fun x => by
    rw [ev]; congr 2; funext i
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  by_cases hd : φ.degree = 0
  · obtain ⟨c, hc⟩ : ∃ c, φ = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_eq_zero hd⟩
    have : Infinite k := IsAlgClosed.instInfinite
    have h1 : ψ = Polynomial.C c * Polynomial.X ^ n := poly_eq_of_units fun t => by
      have e : (t : k) • a + (1 : k) • b = (t : k) • ((1 : k) • a + ((t : k)⁻¹) • b) := by
        rw [smul_add, smul_smul, smul_smul, mul_one, mul_inv_cancel₀ t.ne_zero]
      rw [hψ, e, hF.eval_smul, ← hφ, hc, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_C]
      exact mul_comm _ _
    refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    rw [← hψ, h1]; simp [hn]
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root φ hd
    exact ⟨1, x, Or.inl one_ne_zero, by rw [← hφ]; exact hx⟩

lemma exists_complement {s t : k} (h : s ≠ 0 ∨ t ≠ 0) : ∃ a b : k, a * t - b * s = 1 := by
  by_cases ht : t = 0
  · have hs : s ≠ 0 := h.resolve_right (not_not_intro ht)
    exact ⟨0, -s⁻¹, by simp [hs]⟩
  · exact ⟨t⁻¹, 0, by simp [ht]⟩

end CubicGIT
