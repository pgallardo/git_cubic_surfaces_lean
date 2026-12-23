import GITCubicSurfaces.Luna.Functions
import GITCubicSurfaces.Limits
import GITCubicSurfaces.Defs.Slice
import TauCeti.RingTheory.Smooth.Retract

/-!
# The chart `X = {I ≠ 0} ⊂ ℙ(V)` and its coordinate ring

Blueprint M8.2. `ringA D` is the algebra of functions `P / Iⁿ` with `P` homogeneous of degree `n d`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

lemma weight_one_apply {σ : Type*} (μ : σ →₀ ℕ) : Finsupp.weight 1 μ = μ.degree := by
  rw [Finsupp.degree_eq_weight_one]; rfl

/-- Coefficients of a form. -/
def coeffs (f : CubicForm k) : Mon3 → k := fun m => f.1.coeff m.1

/-- The form with given coefficients. -/
noncomputable def formOf (t : Mon3 → k) : CubicForm k :=
  ⟨∑ m : Mon3, monomial m.1 (t m), Submodule.sum_mem _ fun m _ => by
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_monomial _ (by simpa [weight_one_apply] using m.2)⟩

lemma coeffs_formOf (t : Mon3 → k) : coeffs (formOf t) = t := by
  classical
  funext m
  simp only [coeffs, formOf, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hn; exact ite_eq_right fun h => hn (Subtype.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coeffs_injective : Function.Injective (coeffs : CubicForm k → _) := by
  intro f g h
  apply Subtype.ext
  ext m
  by_cases hm : m.degree = 3
  · exact congrFun h ⟨m, hm⟩
  · have h1 : ∀ f : CubicForm k, f.1.coeff m = 0 := fun f => by
      by_contra hne
      exact hm (by simpa [weight_one_apply] using f.2 hne)
    rw [h1, h1]

lemma formOf_coeffs (f : CubicForm k) : formOf (coeffs f) = f :=
  coeffs_injective (coeffs_formOf _)

lemma coeffs_smul (c : k) (f : CubicForm k) : coeffs (c • f) = c • coeffs f := by
  funext m; simp [coeffs]

variable (k) in
/-- An invariant that does not vanish at `f₀`. -/
structure ChartData where
  d : ℕ
  hd : 0 < d
  I : MvPolynomial Mon3 k
  hI : I.IsHomogeneous d
  hinv : IsInvariant I
  h₀ : evalAt I (f₀ : CubicForm k) ≠ 0

namespace ChartData
variable (D : ChartData k)

/-- The forms with `I ≠ 0`. -/
abbrev XI : Type u := {f : CubicForm k // evalAt D.I f ≠ 0}

noncomputable instance : MulAction SL(4, k) D.XI where
  smul g f := ⟨g • f.1, by rw [D.hinv]; exact f.2⟩
  one_smul f := Subtype.ext (one_smul _ f.1)
  mul_smul g h f := Subtype.ext (mul_smul g h f.1)

lemma smul_coe (g : SL(4, k)) (f : D.XI) : (g • f).1 = g • f.1 := rfl

/-- The point `f₀`. -/
noncomputable def x₀ : D.XI := ⟨f₀, D.h₀⟩

/-- Functions `P / Iⁿ` with `P` homogeneous of degree `n d`. -/
def ringA : Subalgebra k (D.XI → k) where
  carrier := {F | ∃ (n : ℕ) (P : MvPolynomial Mon3 k), P.IsHomogeneous (n * D.d) ∧
    ∀ f, F f * evalAt D.I f.1 ^ n = evalAt P f.1}
  mul_mem' := by
    rintro F G ⟨n, P, hPh, hP⟩ ⟨m, Q, hQh, hQ⟩
    refine ⟨n + m, P * Q, by rw [add_mul]; exact hPh.mul hQh, fun x => ?_⟩
    simp only [evalAt] at hP hQ ⊢
    rw [map_mul, ← hP, ← hQ, Pi.mul_apply]; ring
  add_mem' := by
    rintro F G ⟨n, P, hPh, hP⟩ ⟨m, Q, hQh, hQ⟩
    refine ⟨n + m, P * D.I ^ m + Q * D.I ^ n, ?_, fun x => ?_⟩
    · refine .add ?_ ?_
      · rw [add_mul]; exact hPh.mul (by simpa [mul_comm] using D.hI.pow m)
      · rw [add_mul, add_comm]; exact hQh.mul (by simpa [mul_comm] using D.hI.pow n)
    · simp only [evalAt] at hP hQ ⊢
      rw [map_add, map_mul, map_mul, ← hP, ← hQ, Pi.add_apply, map_pow, map_pow]; ring
  algebraMap_mem' r := ⟨0, C r, by simpa using isHomogeneous_C _ r, fun x => by simp [evalAt]⟩

variable {D}

lemma mem_ringA {n : ℕ} {P : MvPolynomial Mon3 k} (hP : P.IsHomogeneous (n * D.d)) :
    (fun f : D.XI => evalAt P f.1 / evalAt D.I f.1 ^ n) ∈ D.ringA :=
  ⟨n, P, hP, fun f => div_mul_cancel₀ _ (pow_ne_zero n f.2)⟩

/-- Evaluation of an invariant after a coordinate change is again a polynomial. -/
lemma exists_poly_smul (g : SL(4, k)) {P : MvPolynomial Mon3 k} {e : ℕ} (hP : P.IsHomogeneous e) :
    ∃ Q : MvPolynomial Mon3 k, Q.IsHomogeneous e ∧ ∀ f : CubicForm k, evalAt Q f = evalAt P (g • f) := by
  obtain ⟨M, hM⟩ := exists_coeff_matrix g
  refine ⟨aeval (fun m : Mon3 => ∑ n, C (M m n) * X n) P, ?_, fun f => ?_⟩
  · have := hP.aeval (fun m : Mon3 => ∑ n, C (M m n) * X n) (n := 1) (fun m =>
      IsHomogeneous.sum _ _ _ fun n _ => by simpa using (isHomogeneous_C _ (M m n)).mul (isHomogeneous_X k n))
    simpa using this
  · have : (fun m : Mon3 => (g • f).1.coeff m.1) =
        fun m => eval (fun n : Mon3 => f.1.coeff n.1) (∑ n, C (M m n) * X n) := by
      funext m; rw [hM]; simp [mul_comm]
    rw [evalAt, evalAt, this, ← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply]

lemma ringA_stable (g : SL(4, k)) (F : D.XI → k) (hF : F ∈ D.ringA) :
    (fun x => F (g⁻¹ • x)) ∈ D.ringA := by
  obtain ⟨n, P, hPh, hP⟩ := hF
  obtain ⟨Q, hQh, hQ⟩ := exists_poly_smul g⁻¹ hPh
  refine ⟨n, Q, hQh, fun f => ?_⟩
  rw [hQ, ← smul_coe, ← hP, smul_coe, D.hinv]

variable (D) in
noncomputable instance : MulSemiringAction SL(4, k) D.ringA := actOn _ ringA_stable

lemma smul_apply (g : SL(4, k)) (F : D.ringA) (x : D.XI) : (g • F).1 x = F.1 (g⁻¹ • x) := rfl

instance : SMulCommClass SL(4, k) k D.ringA := ⟨fun _ _ _ => rfl⟩

/-- Functions in `ringA` are invariant under scaling. -/
lemma ringA_scale (F : D.ringA) (f f' : D.XI) {c : k} (hc : c ≠ 0) (h : f'.1 = c • f.1) :
    F.1 f' = F.1 f := by
  obtain ⟨n, P, hPh, hP⟩ := F.2
  have h1 := hP f'
  rw [h, evalAt_smul D.hI, evalAt_smul hPh, ← hP f, mul_pow, ← pow_mul, mul_comm D.d n] at h1
  have h2 : (c ^ (n * D.d) * evalAt D.I f.1 ^ n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ f.2)
  apply mul_right_cancel₀ h2
  rw [h1]; ring

/-! ### Points with values in an algebra -/

variable (D) in
/-- `f_n f_m^{d-1} / I`. -/
noncomputable def T (m n : Mon3) : D.ringA :=
  ⟨fun f => evalAt (X n * X m ^ (D.d - 1)) f.1 / evalAt D.I f.1 ^ 1, mem_ringA (by
    have := (isHomogeneous_X k n).mul ((isHomogeneous_X k m).pow (D.d - 1))
    have e : 1 + 1 * (D.d - 1) = 1 * D.d := by have := D.hd; omega
    rwa [e] at this)⟩

lemma T_apply (m n : Mon3) (f : D.XI) :
    (D.T m n).1 f = coeffs f.1 n * coeffs f.1 m ^ (D.d - 1) / evalAt D.I f.1 := by
  simp [T, evalAt, coeffs]

/-- An algebra map from `ringA` in coordinates. -/
lemma point_formula {R : Type u} [CommRing R] [Algebra k R] (Φ : D.ringA →ₐ[k] R) (m : Mon3)
    (F : D.ringA) (n : ℕ) (P : MvPolynomial Mon3 k) (hPh : P.IsHomogeneous (n * D.d))
    (hP : ∀ f, F.1 f * evalAt D.I f.1 ^ n = evalAt P f.1) :
    aeval (fun j => Φ (D.T m j)) P = Φ F * Φ (D.T m m) ^ ((D.d - 1) * n) := by
  have h1 : aeval (fun j => Φ (D.T m j)) P = Φ (aeval (D.T m) P) := by
    have : aeval (fun j => Φ (D.T m j)) = Φ.comp (aeval (D.T m)) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    rw [this]; rfl
  rw [h1, ← map_pow, ← map_mul]
  congr 1
  apply Subtype.ext; funext f
  have h2 : (aeval (D.T m) P).1 f = eval (fun j => (D.T m j).1 f) P := by
    have : (evPt D.ringA f).comp (aeval (D.T m)) = aeval (fun j => (D.T m j).1 f) := by
      apply MvPolynomial.algHom_ext; intro i; simp [evPt_apply]
    have h := DFunLike.congr_fun this P
    rw [aeval_eq_eval] at h; exact h
  rw [h2]
  set c := coeffs f.1 m ^ (D.d - 1) / evalAt D.I f.1 with hc
  have h3 : (fun j => (D.T m j).1 f) = c • coeffs f.1 := by
    funext j; rw [T_apply, Pi.smul_apply, smul_eq_mul, hc]; ring
  have h4 : (D.T m m).1 f = coeffs f.1 m ^ D.d / evalAt D.I f.1 := by
    rw [T_apply, ← pow_succ', Nat.sub_add_cancel D.hd]
  change _ = F.1 f * ((D.T m m).1 f) ^ ((D.d - 1) * n)
  have h5 := hP f
  rw [h3, hPh.eval_smul, h4]
  change _ * evalAt P f.1 = _
  rw [← h5, hc, div_pow, div_pow, ← pow_mul, ← pow_mul]
  have hne := f.2
  field_simp
  have hd := D.hd
  obtain ⟨e, he⟩ : ∃ e, D.d = e + 1 := ⟨D.d - 1, by omega⟩
  simp only [he, Nat.add_sub_cancel]
  ring

/-- `T m m = f_m^d / I` generate the unit ideal. -/
lemma exists_T_ne_zero {K : Type u} [Field K] [Algebra k K] (Φ : D.ringA →ₐ[k] K) :
    ∃ m, Φ (D.T m m) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let G : (Mon3 →₀ ℕ) → D.ringA := fun μ => if h : μ.degree = D.d then
    ⟨fun f => evalAt (monomial μ (D.I.coeff μ)) f.1 / evalAt D.I f.1 ^ 1,
      mem_ringA (isHomogeneous_monomial _ (by simpa [weight_one_apply] using h))⟩ else 0
  have hG : ∀ μ, μ.degree = D.d → ∀ f, (G μ).1 f = evalAt (monomial μ (D.I.coeff μ)) f.1 / evalAt D.I f.1 := by
    intro μ h f; simp only [G, dite_eq_left h, pow_one]
  have hG0 : ∀ μ, μ.degree = D.d → Φ (G μ) = 0 := by
    intro μ hμ
    obtain ⟨m, hm⟩ : ∃ m, μ m ≠ 0 := by
      by_contra h; push Not at h
      have : μ = 0 := Finsupp.ext h
      rw [this] at hμ; have := D.hd; simp at hμ; omega
    have h1 : G μ ^ D.d = algebraMap k _ (D.I.coeff μ ^ D.d) * ∏ j : Mon3, D.T j j ^ μ j := by
      apply Subtype.ext; funext f
      have h2 : (∏ j : Mon3, D.T j j ^ μ j).1 f = ∏ j : Mon3, ((D.T j j).1 f) ^ μ j := by
        have := map_prod (evPt D.ringA f) (fun j : Mon3 => D.T j j ^ μ j) Finset.univ
        simpa [evPt_apply] using this
      change ((G μ).1 f) ^ D.d = D.I.coeff μ ^ D.d * (∏ j : Mon3, D.T j j ^ μ j).1 f
      have h3 : ∀ j, (D.T j j).1 f = coeffs f.1 j ^ D.d / evalAt D.I f.1 := fun j => by
        rw [T_apply, ← pow_succ', Nat.sub_add_cancel D.hd]
      have h4 : ∏ j : Mon3, evalAt D.I f.1 ^ μ j = evalAt D.I f.1 ^ D.d := by
        rw [Finset.prod_pow_eq_pow_sum, ← hμ, Finsupp.degree_eq_sum]
      rw [h2, hG μ hμ]
      simp only [h3, div_pow, Finset.prod_div_distrib]
      rw [h4, evalAt, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_pow,
        ← Finset.prod_pow, mul_div_assoc]
      congr 2
      exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm]; rfl
    have h5 : Φ (G μ) ^ D.d = 0 := by
      rw [← map_pow, h1, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ m), mul_zero]
      rw [map_pow, hcon, zero_pow hm]
    exact pow_eq_zero_iff D.hd.ne' |>.mp h5
  have hsum : ∑ μ ∈ D.I.support, G μ = 1 := by
    apply Subtype.ext; funext f
    have h2 : (∑ μ ∈ D.I.support, G μ).1 f = ∑ μ ∈ D.I.support, (G μ).1 f := by
      have := map_sum (evPt D.ringA f) G D.I.support
      simpa [evPt_apply] using this
    rw [h2, Finset.sum_congr rfl fun μ hμ => hG μ (by
      have := D.hI (mem_support_iff.mp hμ); simpa [weight_one_apply] using this) f, ← Finset.sum_div]
    have h3 : ∑ μ ∈ D.I.support, evalAt (monomial μ (D.I.coeff μ)) f.1 = evalAt D.I f.1 := by
      simp only [evalAt]; rw [← map_sum, ← as_sum]
    rw [h3, div_self f.2]; rfl
  have : Φ 1 = 0 := by
    rw [← hsum, map_sum]
    exact Finset.sum_eq_zero fun μ hμ => hG0 μ (by
      have := D.hI (mem_support_iff.mp hμ); simpa [weight_one_apply] using this)
  rw [map_one] at this; exact one_ne_zero this

/-- Points of `ringA` are points of `X`. -/
lemma ringA_exists_pt (Φ : D.ringA →ₐ[k] k) : ∃ f, Φ = evPt _ f := by
  obtain ⟨m, hm⟩ := exists_T_ne_zero Φ
  have hI := point_formula Φ m 1 1 D.I (by simpa using D.hI) (fun f => by
    change 1 * _ = _; rw [one_mul, pow_one])
  have hev : ∀ P : MvPolynomial Mon3 k, evalAt P (formOf fun j => Φ (D.T m j)) =
      aeval (fun j => Φ (D.T m j)) P := fun P => by
    rw [aeval_eq_eval, evalAt]
    exact congrArg (fun c => eval c P) (coeffs_formOf _)
  let f : D.XI := ⟨formOf fun j => Φ (D.T m j), by
    rw [hev, hI, map_one, one_mul]; exact pow_ne_zero _ hm⟩
  refine ⟨f, AlgHom.ext fun F => ?_⟩
  obtain ⟨n, P, hPh, hP⟩ := F.2
  have h1 := point_formula Φ m F n P hPh hP
  have h2 := hP f
  rw [← hev] at h1
  rw [h1] at h2
  change F.1 f * evalAt D.I (formOf _) ^ n = _ at h2
  rw [hev, hI, map_one, one_mul, mul_one, ← pow_mul] at h2
  rw [evPt_apply]
  exact (mul_right_cancel₀ (pow_ne_zero _ hm) h2).symm

end ChartData
end CubicGIT
