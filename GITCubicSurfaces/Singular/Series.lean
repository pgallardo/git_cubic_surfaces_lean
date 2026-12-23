import Mathlib

/-!
# Power series in three variables

Blueprint items M4.1 to M4.4: division by the variables, a fixed-point factorization that replaces
the splitting lemma, changes of coordinates, and roots of units. No project axiom is used.
-/

namespace CubicGIT

open MvPowerSeries

universe u
variable {k : Type u} [Field k]

/-- `k[[X,Y,Z]]`. -/
abbrev Ser (k : Type u) [Field k] := MvPowerSeries (Fin 3) k

variable (k) in
/-- The maximal ideal `(X,Y,Z)`. -/
noncomputable abbrev mm : Ideal (Ser k) := Ideal.span (Set.range MvPowerSeries.X)

lemma X_mem_mm (i : Fin 3) : (X i : Ser k) ∈ mm k := Ideal.subset_span ⟨i, rfl⟩

/-- Every series without constant term is `X s₀ + Y s₁ + Z s₂`. -/
lemma exists_eq_sum_X {f : Ser k} (hf : constantCoeff f = 0) :
    ∃ s : Fin 3 → Ser k, f = X 0 * s 0 + X 1 * s 1 + X 2 * s 2 := by
  classical
  let rem : Fin 3 → Ser k → Ser k := fun i g m => if m i = 0 then coeff m g else 0
  have hrem : ∀ i g m, coeff m (rem i g) = if m i = 0 then coeff m g else 0 := fun _ _ _ => rfl
  have hdvd : ∀ i g, X i ∣ g - rem i g := by
    intro i g
    rw [X_dvd_iff]
    intro m hm
    rw [map_sub, hrem, ite_eq_left hm, sub_self]
  obtain ⟨s0, h0⟩ := hdvd 0 f
  obtain ⟨s1, h1⟩ := hdvd 1 (rem 0 f)
  obtain ⟨s2, h2⟩ := hdvd 2 (rem 1 (rem 0 f))
  have h3 : rem 2 (rem 1 (rem 0 f)) = 0 := by
    ext m
    simp only [hrem, map_zero]
    split_ifs with a b c
    · have : m = 0 := by ext j; fin_cases j <;> assumption
      rw [this, coeff_zero_eq_constantCoeff_apply, hf]
    all_goals rfl
  refine ⟨![s0, s1, s2], ?_⟩
  simp only [Matrix.cons_val]
  rw [← h0, ← h1, ← h2, h3]; ring

lemma mem_mm_iff {f : Ser k} : f ∈ mm k ↔ constantCoeff f = 0 := by
  constructor
  · intro h
    have : mm k ≤ RingHom.ker (constantCoeff (σ := Fin 3) (R := k)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
    exact this h
  · intro h
    obtain ⟨s, rfl⟩ := exists_eq_sum_X h
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (X_mem_mm 0))
      (Ideal.mul_mem_right _ _ (X_mem_mm 1))) (Ideal.mul_mem_right _ _ (X_mem_mm 2))

/-- Division of an element of `(X,Y,Z)^(n+1)` by `X`, `Y` and `Z^(n+1)` (blueprint M4.1). -/
lemma exists_div_pow (n : ℕ) {E : Ser k} (hE : E ∈ mm k ^ (n + 1)) :
    ∃ a ∈ mm k ^ n, ∃ b ∈ mm k ^ n, ∃ t, E = X 0 * a + X 1 * b + X 2 ^ (n + 1) * t := by
  induction n generalizing E with
  | zero =>
    rw [zero_add, pow_one] at hE
    obtain ⟨s, hs⟩ := exists_eq_sum_X (mem_mm_iff.mp hE)
    exact ⟨s 0, by simp, s 1, by simp, s 2, by simpa using hs⟩
  | succ n ih =>
    rw [pow_succ] at hE
    induction hE using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      obtain ⟨a, ha, b, hb, t, rfl⟩ := ih hx
      obtain ⟨s, rfl⟩ := exists_eq_sum_X (mem_mm_iff.mp hy)
      have hZ : (X 2 : Ser k) ^ (n + 1) ∈ mm k ^ (n + 1) := Ideal.pow_mem_pow (X_mem_mm 2) _
      refine ⟨a * (X 0 * s 0 + X 1 * s 1 + X 2 * s 2) + X 2 ^ (n + 1) * (t * s 0), ?_,
        b * (X 0 * s 0 + X 1 * s 1 + X 2 * s 2) + X 2 ^ (n + 1) * (t * s 1), ?_, t * s 2, by ring⟩
      · exact Ideal.add_mem _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hy)
          (Ideal.mul_mem_right _ _ hZ)
      · exact Ideal.add_mem _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hb hy)
          (Ideal.mul_mem_right _ _ hZ)
    | add x _ y _ hx hy =>
      obtain ⟨a, ha, b, hb, t, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', t', rfl⟩ := hy
      exact ⟨a + a', Ideal.add_mem _ ha ha', b + b', Ideal.add_mem _ hb hb', t + t', by ring⟩

/-- Coefficients of low degree vanish on powers of the maximal ideal. -/
lemma coeff_eq_zero_of_mem_pow {n : ℕ} {f : Ser k} (hf : f ∈ mm k ^ n) {m : Fin 3 →₀ ℕ}
    (hm : m.degree < n) : coeff m f = 0 := by
  classical
  induction n generalizing f m with
  | zero => omega
  | succ n ih =>
    rw [pow_succ] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h2 : p.2 = 0
      · rw [h2, coeff_zero_eq_constantCoeff_apply, mem_mm_iff.mp hy, mul_zero]
      · have h3 : p.2.degree ≠ 0 := fun h => h2 ((Finsupp.degree_eq_zero_iff _).mp h)
        have h4 : p.1.degree + p.2.degree = m.degree := by rw [← hp', map_add]
        rw [ih hx (by omega), zero_mul]
    | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]

/-! ### Limits -/

lemma eq_zero_of_mem_pow {f : Ser k} (h : ∀ n, f ∈ mm k ^ n) : f = 0 := by
  ext m
  rw [coeff_eq_zero_of_mem_pow (h (m.degree + 1)) (Nat.lt_succ_self _), map_zero]

lemma exists_limit (f : ℕ → Ser k) (h : ∀ n, f (n + 1) - f n ∈ mm k ^ n) :
    ∃ L, ∀ n, f n - L ∈ mm k ^ n := by
  have hle : ∀ m n, m ≤ n → f n - f m ∈ mm k ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have : f (n + 1) - f m = (f (n + 1) - f n) + (f n - f m) := by ring
      rw [this]; exact Ideal.add_mem _ (Ideal.pow_le_pow_right hn (h n)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := mm k) (M := Ser k) f (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]; exact hle m n hmn)
  refine ⟨L, fun n => ?_⟩
  have := hL n
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this

/-- Dependent choice along the natural numbers. -/
lemma exists_dep_seq {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop) (x : α) (h0 : P 0 x)
    (hs : ∀ n x, P n x → ∃ y, P (n + 1) y ∧ R n x y) :
    ∃ f : ℕ → α, ∀ n, P n (f n) ∧ R n (f n) (f (n + 1)) := by
  choose! g hg hR using hs
  let f : ℕ → α := fun n => Nat.rec x (fun n y => g n y) n
  have hP : ∀ n, P n (f n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact hg n _ ih
  exact ⟨f, fun n => ⟨hP n, hR n _ (hP n)⟩⟩

/-- **Fixed-point factorization** (blueprint M4.2, Lemma F). It replaces the splitting lemma. -/
theorem exists_factor (d : ℕ) (hd : d ≤ 3) (u₀ : Ser k) {c : Ser k} (hc : c ∈ mm k ^ 3) :
    ∃ a ∈ mm k ^ 2, ∃ b ∈ mm k ^ 2, ∃ u,
      X 0 * X 1 + X 2 ^ d * u₀ + c = (X 0 + a) * (X 1 + b) + X 2 ^ d * u := by
  let err : Ser k × Ser k × Ser k → Ser k := fun x =>
    X 0 * X 1 + X 2 ^ d * u₀ + c - (X 0 + x.1) * (X 1 + x.2.1) - X 2 ^ d * x.2.2
  obtain ⟨f, hf⟩ := exists_dep_seq
    (fun n x => x.1 ∈ mm k ^ 2 ∧ x.2.1 ∈ mm k ^ 2 ∧ err x ∈ mm k ^ (n + 3))
    (fun n x y => y.1 - x.1 ∈ mm k ^ n ∧ y.2.1 - x.2.1 ∈ mm k ^ n ∧ y.2.2 - x.2.2 ∈ mm k ^ n)
    (0, 0, u₀) ⟨Ideal.zero_mem _, Ideal.zero_mem _, by
      have : err (0, 0, u₀) = c := by simp only [err]; ring
      rw [this]; exact hc⟩ (by
      rintro n ⟨a, b, u⟩ ⟨ha, hb, hE⟩
      obtain ⟨α, hα, β, hβ, t, ht⟩ := exists_div_pow (n + 2) hE
      have hle : mm k ^ (n + 2) ≤ mm k ^ 2 := Ideal.pow_le_pow_right (by omega)
      have hle' : mm k ^ (n + 2) ≤ mm k ^ n := Ideal.pow_le_pow_right (by omega)
      refine ⟨(a + β, b + α, u + X 2 ^ (n + 3 - d) * t), ⟨Ideal.add_mem _ ha (hle hβ),
        Ideal.add_mem _ hb (hle hα), ?_⟩, ?_, ?_, ?_⟩
      · have hz : (X 2 : Ser k) ^ d * X 2 ^ (n + 3 - d) = X 2 ^ (n + 2 + 1) := by
          rw [← pow_add]; congr 1; omega
        have : err (a + β, b + α, u + X 2 ^ (n + 3 - d) * t) = -(a * α + b * β + β * α) := by
          have e : err (a + β, b + α, u + X 2 ^ (n + 3 - d) * t) = err (a, b, u) - X 0 * α - X 1 * β
              - (X 2 ^ d * X 2 ^ (n + 3 - d)) * t - (a * α + b * β + β * α) := by
            simp only [err]; ring
          rw [e, hz, ht]; ring
        rw [this, neg_mem_iff, show n + 1 + 3 = 2 + (n + 2) by omega, pow_add]
        exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_mul ha hα) (Ideal.mul_mem_mul hb hβ))
          (Ideal.mul_mem_mul (hle hβ) hα)
      · simpa using hle' hβ
      · simpa using hle' hα
      · have : (X 2 : Ser k) ^ (n + 3 - d) * t ∈ mm k ^ n := Ideal.mul_mem_right _ _
          (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (X_mem_mm 2) (n + 3 - d)))
        simpa using this)
  obtain ⟨a, ha⟩ := exists_limit (fun n => (f n).1) fun n => (hf n).2.1
  obtain ⟨b, hb⟩ := exists_limit (fun n => (f n).2.1) fun n => (hf n).2.2.1
  obtain ⟨u, hu⟩ := exists_limit (fun n => (f n).2.2) fun n => (hf n).2.2.2
  refine ⟨a, ?_, b, ?_, u, ?_⟩
  · have := Ideal.sub_mem _ (hf 2).1.1 (ha 2); simpa using this
  · have := Ideal.sub_mem _ (hf 2).1.2.1 (hb 2); simpa using this
  · rw [← sub_eq_zero]
    refine eq_zero_of_mem_pow fun n => ?_
    have h1 : err (f n) ∈ mm k ^ n := Ideal.pow_le_pow_right (by omega) (hf n).1.2.2
    have h2 : X 0 * X 1 + X 2 ^ d * u₀ + c - ((X 0 + a) * (X 1 + b) + X 2 ^ d * u) =
        err (f n) + (((f n).1 - a) * (X 1 + (f n).2.1) + (X 0 + a) * ((f n).2.1 - b)
          + X 2 ^ d * ((f n).2.2 - u)) := by
      simp only [err]; ring
    rw [h2]
    exact Ideal.add_mem _ h1 (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ha n))
      (Ideal.mul_mem_left _ _ (hb n))) (Ideal.mul_mem_left _ _ (hu n)))

/-- **Roots of units** (blueprint M4.4). -/
theorem exists_root_of_unit [IsAlgClosed k] [CharZero k] (n : ℕ) (hn : 0 < n)
    (u : Ser k) (hu : constantCoeff u ≠ 0) : ∃ v, v ^ n = u := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hn
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hc; exact hu hc.symm
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (I := mm k) (Polynomial.X ^ n - Polynomial.C u)
    (Polynomial.monic_X_pow_sub_C u hn.ne') (MvPowerSeries.C c)
    (by apply mem_mm_iff.mpr; simp [hc])
    (by
      have : IsUnit (Polynomial.eval (MvPowerSeries.C (σ := Fin 3) c)
          (Polynomial.derivative (Polynomial.X ^ n - Polynomial.C u))) := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff]
        simp [Polynomial.derivative_X_pow, hc0, hn.ne']
      exact this.map _)
  exact ⟨a, by simpa [Polynomial.IsRoot, sub_eq_zero] using ha⟩

/-! ### Changes of coordinates (M4.3) -/

/-- A surjective endomorphism of a Noetherian ring is injective. -/
lemma injective_of_surjective_of_noetherian {R : Type*} [CommRing R] [IsNoetherianRing R]
    (φ : R →+* R) (h : Function.Surjective φ) : Function.Injective φ := by
  have hsurj : ∀ n : ℕ, Function.Surjective ⇑(φ ^ n) := fun n => by
    induction n with
    | zero => exact fun x => ⟨x, by rw [pow_zero]; rfl⟩
    | succ n ih =>
      have e : ⇑(φ ^ (n + 1)) = ⇑(φ ^ n) ∘ ⇑φ := by rw [pow_succ]; rfl
      rw [e]; exact ih.comp h
  let K : ℕ →o Ideal R :=
    { toFun := fun n => RingHom.ker (φ ^ n)
      monotone' := monotone_nat_of_le_succ fun n x hx => by
        rw [RingHom.mem_ker] at hx ⊢
        rw [pow_succ']; change φ ((φ ^ n) x) = 0; rw [hx, map_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing R› K
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := hsurj n x
  have h1 : y ∈ K (n + 1) := by
    change (φ ^ (n + 1)) y = 0
    rw [pow_succ']; exact hx
  rw [← hn (n + 1) (Nat.le_succ n)] at h1
  exact h1

/-- **Formal change of coordinates** (blueprint M4.3): series `x_i = w_i X_i + O(2)` with `w_i ≠ 0`
are coordinates. -/
theorem exists_autom (x : Fin 3 → Ser k) (w : Fin 3 → k) (hw : ∀ i, w i ≠ 0)
    (hx : ∀ i, x i - C (w i) * X i ∈ mm k ^ 2) :
    ∃ φ : Ser k ≃ₐ[k] Ser k, ∀ i, φ (X i) = x i := by
  have hxm : ∀ i, x i ∈ mm k := fun i => by
    have h1 : x i - C (w i) * X i ∈ mm k := Ideal.pow_le_self two_ne_zero (hx i)
    simpa using Ideal.add_mem _ h1 (Ideal.mul_mem_left _ (C (w i)) (X_mem_mm i))
  have hsub : HasSubst x := hasSubst_of_constantCoeff_zero fun i => mem_mm_iff.mp (hxm i)
  let φ : Ser k →ₐ[k] Ser k := substAlgHom hsub
  have hφX : ∀ i, φ (X i) = x i := fun i => substAlgHom_X hsub i
  have hmap : (mm k).map (φ : Ser k →+* Ser k) = mm k := by
    rw [Ideal.map_span, ← Set.range_comp]
    have hr : Set.range ((φ : Ser k →+* Ser k) ∘ X) = Set.range x := by
      congr 1; funext i; exact hφX i
    rw [hr]
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hxm i
    · refine Submodule.le_of_le_smul_of_le_jacobson (I := mm k)
        (Submodule.fg_span (Set.finite_range _)) (IsAdicComplete.le_jacobson _) ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have e : (X i : Ser k) = C (w i)⁻¹ * x i + -(C (w i)⁻¹ * (x i - C (w i) * X i)) := by
        have : (C (w i)⁻¹ : Ser k) * C (w i) = 1 := by rw [← map_mul, inv_mul_cancel₀ (hw i), map_one]
        linear_combination -(X i) * this
      rw [e]
      refine Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) ?_
      rw [smul_eq_mul, ← pow_two]
      exact neg_mem (Ideal.mul_mem_left _ _ (hx i))
  have hsurj : Function.Surjective φ := by
    have h1 : IsHausdorff ((mm k).map (φ : Ser k →+* Ser k)) (Ser k) := by rw [hmap]; infer_instance
    refine surjective_of_mk_map_comp_surjective (φ : Ser k →+* Ser k) (I := mm k) ?_
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨C (constantCoeff y), ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, hmap, mem_mm_iff]
    have : (φ : Ser k →+* Ser k) (C (constantCoeff y)) = C (constantCoeff y) :=
      φ.commutes (constantCoeff y)
    rw [this]; simp
  have hinj := injective_of_surjective_of_noetherian (φ : Ser k →+* Ser k) hsurj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφX⟩

/-- `k[[X,Y,Z]]/(x₀x₁ + x₂^m) ≅ k[[X,Y,Z]]/(XY + Z^m)` for coordinates `x`. -/
theorem quotient_equiv (x : Fin 3 → Ser k) (w : Fin 3 → k) (hw : ∀ i, w i ≠ 0)
    (hx : ∀ i, x i - C (w i) * X i ∈ mm k ^ 2) (m : ℕ) {g : Ser k} (hg : g = x 0 * x 1 + x 2 ^ m) :
    Nonempty ((Ser k ⧸ Ideal.span {g}) ≃ₐ[k] (Ser k ⧸ Ideal.span {(X 0 * X 1 + X 2 ^ m : Ser k)})) := by
  obtain ⟨φ, hφ⟩ := exists_autom x w hw hx
  refine ⟨(Ideal.quotientEquivAlg _ _ φ ?_).symm⟩
  rw [Ideal.map_span, Set.image_singleton]
  congr 2
  simp [hg, hφ]

end CubicGIT
