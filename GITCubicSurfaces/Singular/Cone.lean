import GITCubicSurfaces.Families.Reduce
import GITCubicSurfaces.Singular.Quadratic
import GITCubicSurfaces.Singular.Transport

/-!
# Singular points and the form `w Q(x,y,z) + c(x,y,z)`

Blueprint items M1.4, M3.6 and M3.8. No project axiom is used.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-! ### Singular points under coordinate changes (M3.6) -/

/-- Chain rule for linear substitutions. -/
lemma pderiv_subst (g : Matrix (Fin 4) (Fin 4) k) (i : Fin 4) (F : MvPolynomial (Fin 4) k) :
    pderiv i (subst g F) = ∑ j, C (g i j) * subst g (pderiv j F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [algHom_C]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : pderiv i (subst g (X n)) = C (g i n) := by
      classical
      rw [subst_X, map_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [pderiv_X_of_ne hj]
      · simp
    have h2 : ∀ j, pderiv j (p * X n) = pderiv j p * X n + p * Pi.single (M := fun _ => MvPolynomial (Fin 4) k) j 1 n := by
      intro j
      classical
      rw [Derivation.leibniz, pderiv_X]; simp [smul_eq_mul]; ring
    simp only [h2, map_mul, map_add, mul_add, Finset.sum_add_distrib]
    rw [Derivation.leibniz, h1, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have h3 : ∑ j, C (g i j) * (subst g p * subst g (Pi.single (M := fun _ => MvPolynomial (Fin 4) k) j 1 n)) =
        subst g p * C (g i n) := by
      rw [Finset.sum_eq_single n]
      · simp [mul_comm]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj.symm]; simp
      · simp
    rw [h3, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Singular points move with the coordinates. -/
lemma singularAt_of_subst {g : Matrix (Fin 4) (Fin 4) k} (hg : g.det ≠ 0) {f h : CubicForm k}
    (hh : h.1 = subst g f.1) {p : Fin 4 → k} (hs : SingularAt h p) : SingularAt f (p ᵥ* g) := by
  obtain ⟨hp, h0, h1⟩ := hs
  refine ⟨fun h => hp ?_, by rw [← eval_subst, ← hh, h0], ?_⟩
  · exact Matrix.eq_zero_of_vecMul_eq_zero hg h
  · have h2 : g *ᵥ (fun j => eval (p ᵥ* g) (pderiv j f.1)) = 0 := by
      funext i
      have := h1 i
      rw [hh, pderiv_subst, map_sum] at this
      simpa [Matrix.mulVec, dotProduct, eval_subst] using this
    exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hg h2) i

/-! ### The form `w Q + c` -/

/-- `F = w Q(x,y,z) + c(x,y,z)` with `Q` quadratic and `c` cubic (article, equation (singpoint)). -/
structure IsCone (F : MvPolynomial (Fin 4) k) (Q c : MvPolynomial (Fin 3) k) : Prop where
  hQ : Q.IsHomogeneous 2
  hc : c.IsHomogeneous 3
  eq : F = X 3 * rename Fin.castSucc Q + rename Fin.castSucc c

lemma mapDomain_three (m : Fin 3 →₀ ℕ) : m.mapDomain Fin.castSucc (3 : Fin 4) = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨i, hi⟩
  exact absurd hi (Fin.castSucc_lt_last i).ne

lemma mapDomain_castSucc (m : Fin 3 →₀ ℕ) (i : Fin 3) :
    m.mapDomain Fin.castSucc i.castSucc = m i :=
  Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) m i

lemma exists_rename {p : MvPolynomial (Fin 4) k} (h : Supp (fun m => m 3 = 0) p) :
    ∃ q : MvPolynomial (Fin 3) k, rename Fin.castSucc q = p := by
  refine exists_rename_eq_of_vars_subset_range p _ (Fin.castSucc_injective 3) fun i hi => ?_
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  have h3 := h m (mem_support_iff.mp hm)
  have : i ≠ Fin.last 3 := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp hmi h3
  exact ⟨i.castPred this, Fin.castSucc_castPred i this⟩

/-- A cubic with no monomial divisible by `w²` has the form `w Q + c`; the supports of `Q` and `c`
are controlled by the support of the cubic. -/
lemma exists_cone_of_supp {F : MvPolynomial (Fin 4) k} (hF : F.IsHomogeneous 3)
    {P : (Fin 4 →₀ ℕ) → Prop} (h : Supp P F) (h3 : Supp (fun m => m 3 ≤ 1) F) :
    ∃ Q c, IsCone F Q c ∧
      (∀ m, Q.coeff m ≠ 0 → P (m.mapDomain Fin.castSucc + Finsupp.single 3 1)) ∧
      ∀ m, c.coeff m ≠ 0 → P (m.mapDomain Fin.castSucc) := by
  obtain ⟨q, r, hF', hq, hr⟩ := exists_div 3 ((h.and h3).and (supp_homog hF))
  obtain ⟨Q, rfl⟩ := exists_rename (hq.mono fun m hm => by simp at hm; omega)
  obtain ⟨c, rfl⟩ := exists_rename (hr.mono fun m hm => hm.2)
  have hinj := Fin.castSucc_injective 3
  refine ⟨Q, c, ⟨?_, ?_, hF'⟩, fun m hm => ?_, fun m hm => ?_⟩
  · exact (IsHomogeneous.rename_isHomogeneous_iff hinj).mp
      (homog_of_supp (hq.mono fun m hm => by simp at hm; omega))
  · exact (IsHomogeneous.rename_isHomogeneous_iff hinj).mp (homog_of_supp (hr.mono fun m hm => hm.1.2))
  · exact (hq _ (by rwa [coeff_rename_mapDomain _ hinj])).1.1
  · exact (hr _ (by rwa [coeff_rename_mapDomain _ hinj])).1.1.1

/-- The last coordinate point. -/
abbrev e3 : Fin 4 → k := Pi.single 3 1

/-- A form singular at `[0:0:0:1]` has the form `w Q + c`. -/
lemma exists_cone_of_singular [CharZero k] {F : CubicForm k} (hs : SingularAt F e3) :
    ∃ Q c, IsCone F.1 Q c := by
  obtain ⟨-, -, h1⟩ := hs
  have h3 : Supp (fun m => m 3 ≤ 1) F.1 := by
    intro m hm
    by_contra hlt
    push Not at hlt
    have hd := supp_homog F.2 m hm
    -- `m = 2 e₃ + e_i` for some `i`
    obtain ⟨i, hi⟩ : ∃ i, m = Finsupp.single 3 2 + Finsupp.single i 1 := by
      have : m 3 = 3 ∨ (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 2) ∨
        (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0 ∧ m 3 = 2) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 2) := by omega
      rcases this with h | h | h | h
      · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp <;> omega
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp <;> omega
      · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp <;> omega
      · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp <;> omega
    have h2 := h1 i
    rw [eval_single (n := 2) F.2.pderiv, coeff_pderiv, ← hi] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · exact hm h
    · exact Nat.cast_add_one_ne_zero _ h
  obtain ⟨Q, c, h, -⟩ := exists_cone_of_supp F.2 (P := fun _ => True) (fun _ _ => trivial) h3
  exact ⟨Q, c, h⟩

lemma e3_castSucc : (e3 : Fin 4 → k) ∘ Fin.castSucc = 0 := by
  funext i
  simp only [Function.comp_apply, Pi.zero_apply]
  exact Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne _

lemma eval_zero_homog {σ : Type*} {p : MvPolynomial σ k} {n : ℕ} (hp : p.IsHomogeneous n) (hn : n ≠ 0) :
    eval (0 : σ → k) p = 0 := by
  have := hp.eval_smul (0 : k) (0 : σ → k)
  rw [smul_zero] at this
  rw [this]; simp [hn]

/-- The form `w Q + c` is singular at `[0:0:0:1]`. -/
lemma IsCone.singularAt {F : CubicForm k} {Q c : MvPolynomial (Fin 3) k} (h : IsCone F.1 Q c) :
    SingularAt F e3 := by
  have ev : ∀ p : MvPolynomial (Fin 3) k, eval (e3 : Fin 4 → k) (rename Fin.castSucc p) = eval 0 p :=
    fun p => by rw [eval_rename, e3_castSucc]
  have hvars : ∀ p : MvPolynomial (Fin 3) k, pderiv (3 : Fin 4) (rename Fin.castSucc p) = 0 := by
    intro p
    refine pderiv_eq_zero_of_notMem_vars fun hm => ?_
    classical
    obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ hm
    exact absurd hi (Fin.castSucc_lt_last i).ne
  refine ⟨fun h0 => one_ne_zero (α := k) (by simpa using congrFun h0 3), ?_, fun i => ?_⟩
  · rw [h.eq]; simp only [map_add, map_mul, ev, eval_zero_homog h.hQ two_ne_zero,
      eval_zero_homog h.hc three_ne_zero, mul_zero, add_zero]
  · rw [h.eq, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show Fin.last 3 = 3 from rfl, hvars, hvars]
      simp only [map_add, map_mul, ev, eval_zero_homog h.hQ two_ne_zero, map_zero, mul_zero,
        zero_mul, add_zero]
    · rw [pderiv_rename (Fin.castSucc_injective 3), pderiv_rename (Fin.castSucc_injective 3)]
      simp only [map_add, map_mul, ev, eval_zero_homog h.hQ two_ne_zero,
        eval_zero_homog h.hQ.pderiv (one_ne_zero), eval_zero_homog h.hc.pderiv (two_ne_zero),
        mul_zero, zero_mul, add_zero]

/-! ### Changes of `x, y, z` -/

/-- The matrix `L ⊕ 1`. -/
def ext3 (L : Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 4) (Fin 4) k :=
  !![L 0 0, L 0 1, L 0 2, 0; L 1 0, L 1 1, L 1 2, 0; L 2 0, L 2 1, L 2 2, 0; 0, 0, 0, 1]

lemma det_ext3 (L : Matrix (Fin 3) (Fin 3) k) : (ext3 L).det = L.det := by
  rw [Matrix.det_fin_three]
  simp [ext3, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma ext3_mul_three (L : Matrix (Fin 3) (Fin 3) k) (M : Matrix (Fin 4) (Fin 4) k) :
    (ext3 L * M) 3 = M 3 := by
  funext j; simp [ext3, Matrix.mul_apply, Fin.sum_univ_four]

lemma IsCone.subst_ext3 {F : MvPolynomial (Fin 4) k} {Q c : MvPolynomial (Fin 3) k}
    (h : IsCone F Q c) (L : Matrix (Fin 3) (Fin 3) k) :
    IsCone (subst (ext3 L) F) (lin3 L Q) (lin3 L c) := by
  have hX : subst (ext3 L) (X 3) = X 3 := by simp [subst_X, ext3, Fin.sum_univ_four]
  have hr : ∀ p, subst (ext3 L) (rename Fin.castSucc p) = rename Fin.castSucc (lin3 L p) := by
    intro p
    have : (subst (ext3 L)).comp (rename Fin.castSucc) = (rename Fin.castSucc).comp (lin3 L) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, rename_X, subst_X, lin3_X, Fin.sum_univ_four, Fin.sum_univ_three]
      fin_cases j <;> simp [ext3]
    exact DFunLike.congr_fun this p
  exact ⟨lin3_homog L h.hQ, lin3_homog L h.hc, by rw [h.eq, map_add, map_mul, hX, hr, hr]⟩

/-- A nonzero vector is the last row of an invertible matrix. -/
lemma exists_matrix_row {p : Fin 4 → k} (hp : p ≠ 0) :
    ∃ M : Matrix (Fin 4) (Fin 4) k, M.det ≠ 0 ∧ M 3 = p := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  simp only [Pi.zero_apply] at hi
  have hrow : ![p 0, p 1, p 2, p 3] = p := by funext j; fin_cases j <;> rfl
  fin_cases i
  · refine ⟨!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; p 0, p 1, p 2, p 3], ?_, hrow⟩
    simpa [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] using hi
  · refine ⟨!![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; p 0, p 1, p 2, p 3], ?_, hrow⟩
    simpa [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] using hi
  · refine ⟨!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; p 0, p 1, p 2, p 3], ?_, hrow⟩
    simpa [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] using hi
  · refine ⟨!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; p 0, p 1, p 2, p 3], ?_, hrow⟩
    simpa [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] using hi

/-- The three possible shapes of the quadratic part at a singular point. -/
def NormalQ (Q : MvPolynomial (Fin 3) k) : Prop :=
  Q = X 0 * X 1 + X 2 ^ 2 ∨ Q = X 0 * X 1 ∨ ∃ a, Q = C a * X 0 ^ 2

/-- **Coordinates at a singular point** (blueprint M3.8 with M3.2). -/
theorem SingularAt.exists_chart [IsAlgClosed k] [CharZero k] {f : CubicForm k} {p : Fin 4 → k}
    (hs : SingularAt f p) : ∃ M : Matrix (Fin 4) (Fin 4) k, M.det ≠ 0 ∧ M 3 = p ∧
      ∃ Q c, IsCone (subst M f.1) Q c ∧ NormalQ Q := by
  obtain ⟨M, hM, hMp⟩ := exists_matrix_row hs.1
  let F : CubicForm k := ⟨subst M f.1, subst_mem M f.2⟩
  have hF : SingularAt F e3 := by
    have hinv : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    have h1 : f.1 = subst M⁻¹ F.1 := by
      change f.1 = subst M⁻¹ (subst M f.1)
      rw [← AlgHom.comp_apply, ← subst_mul, Matrix.nonsing_inv_mul _ hinv, subst_one]; rfl
    have h2 := singularAt_of_subst (g := M⁻¹) (f := F) (h := f)
      (by rw [Matrix.det_nonsing_inv]; rw [Ring.inverse_eq_inv']; exact inv_ne_zero hM) h1 hs
    have h3 : p ᵥ* M⁻¹ = e3 := by
      rw [← hMp, show M 3 = e3 ᵥ* M from (Matrix.single_one_vecMul _ _).symm, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ hinv, Matrix.vecMul_one]
    rwa [h3] at h2
  obtain ⟨Q, c, h⟩ := exists_cone_of_singular hF
  obtain ⟨L, hL, hn⟩ := quad_normal h.hQ
  refine ⟨ext3 L * M, by rw [Matrix.det_mul, det_ext3]; exact mul_ne_zero hL hM,
    by rw [ext3_mul_three, hMp], lin3 L Q, lin3 L c, ?_, hn⟩
  rw [subst_mul]; exact h.subst_ext3 L

/-! ### Cones and the families (M1.4) -/

lemma supp_rename (p : MvPolynomial (Fin 3) k) :
    Supp (fun m => m 3 = 0) (rename Fin.castSucc p) := fun m hm => by
  obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ hm
  exact mapDomain_three u

lemma IsCone.homog {F : MvPolynomial (Fin 4) k} {Q c : MvPolynomial (Fin 3) k} (h : IsCone F Q c) :
    (rename Fin.castSucc c : MvPolynomial (Fin 4) k).IsHomogeneous 3 := h.hc.rename_isHomogeneous

lemma supp_sq (i : Fin 4) (a : k) :
    Supp (fun m => m = Finsupp.single i 1 + Finsupp.single i 1) (C a * X i ^ 2) := by
  rw [pow_two]
  refine Supp.mul (supp_C a) (Supp.mul (supp_X i) (supp_X i) (R := fun m =>
    m = Finsupp.single i 1 + Finsupp.single i 1) ?_) ?_
  · rintro _ _ rfl rfl; rfl
  · rintro _ _ rfl rfl; simp

/-- If the quadratic part is `XY` or `aX²`, the form lies in `N₁`. -/
lemma IsCone.suppIn_N1 {F : MvPolynomial (Fin 4) k} {Q c : MvPolynomial (Fin 3) k}
    (h : IsCone F Q c) (hQ : Q = X 0 * X 1 ∨ ∃ a, Q = C a * X 0 ^ 2) : SuppIn N1 F := by
  apply suppIn_of_supp
  rw [h.eq]
  refine Supp.add ?_ ((supp_rename c).mono fun m hm => by simp [N1, hm])
  rcases hQ with rfl | ⟨a, rfl⟩
  · rw [map_mul, rename_X, rename_X]
    refine Supp.mul (supp_X 3) (Supp.mul (supp_X _) (supp_X _) (R := fun m =>
      m = Finsupp.single 0 1 + Finsupp.single 1 1) (by rintro _ _ rfl rfl; rfl)) ?_
    rintro _ _ rfl rfl; simp [N1]
  · rw [map_mul, map_pow, rename_X, rename_C]
    refine Supp.mul (supp_X 3) (supp_sq 0 a) ?_
    rintro _ _ rfl rfl; simp [N1]

/-- If the quadratic part is `XY` and `c` has no `z³` term, the form lies in `U₃`. -/
lemma IsCone.suppIn_U3 {F : MvPolynomial (Fin 4) k} {c : MvPolynomial (Fin 3) k}
    (h : IsCone F (X 0 * X 1) c) (hc : eval ![0, 0, 1] c = 0) : SuppIn U3 F := by
  apply suppIn_of_supp
  rw [h.eq]
  refine Supp.add ?_ (((supp_rename c).and (supp_homog h.homog)).and
    (Q := fun m => m ≠ Finsupp.single 2 3) ?_ |>.mono ?_)
  · rw [map_mul, rename_X, rename_X]
    refine Supp.mul (supp_X 3) (Supp.mul (supp_X _) (supp_X _) (R := fun m =>
      m = Finsupp.single 0 1 + Finsupp.single 1 1) (by rintro _ _ rfl rfl; rfl)) ?_
    rintro _ _ rfl rfl; simp [U3]
  · rintro m hm rfl
    apply hm
    rw [← eval_single h.homog, eval_rename, ← hc]
    congr 2; funext i; fin_cases i <;> rfl
  · rintro m ⟨⟨h1, h2⟩, h3⟩
    have : m 2 ≠ 3 := fun h0 => h3 (eq_single_of_fin4 fun j => by
      fin_cases j <;> simp <;> omega)
    simp [U3]; omega

/-- If the quadratic part is `aX²`, the form lies in `U₂`. -/
lemma IsCone.suppIn_U2 {F : MvPolynomial (Fin 4) k} {c : MvPolynomial (Fin 3) k} {a : k}
    (h : IsCone F (C a * X 0 ^ 2) c) : SuppIn U2 F := by
  apply suppIn_of_supp
  rw [h.eq]
  refine Supp.add ?_ (((supp_rename c).and (supp_homog h.homog)).mono ?_)
  · rw [map_mul, map_pow, rename_X, rename_C]
    refine Supp.mul (supp_X 3) (supp_sq 0 a) ?_
    rintro _ _ rfl rfl; simp [U2]
  · rintro m ⟨h1, h2⟩
    simp [U2]; omega

/-- A form in `N₁` is `w Q + c` with `Q = 0` on `x = 0`. -/
lemma exists_cone_N1 {F : MvPolynomial (Fin 4) k} (hF : F.IsHomogeneous 3) (h : SuppIn N1 F) :
    ∃ Q c, IsCone F Q c ∧ ∀ v : Fin 3 → k, v 0 = 0 → eval v Q = 0 := by
  have hs := supp_of_suppIn ⟨F, hF⟩ h
  obtain ⟨Q, c, hc, hQ, -⟩ := exists_cone_of_supp hF hs
    (hs.mono fun m hm => by simp [N1] at hm; omega)
  refine ⟨Q, c, hc, fun v hv => ?_⟩
  rw [eval_eq', Finset.sum_eq_zero]
  intro m hm
  have := (hQ m (mem_support_iff.mp hm)).2
  have h0 : m 0 ≠ 0 := by
    have e0 := mapDomain_castSucc m 0
    have e3 := mapDomain_three m
    simp only [N1, add_apply, e3] at this
    simp at this e0
    omega
  rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [hv, zero_pow h0]), mul_zero]

/-- A form in `U₃` is `w Q + c` with `Q` in `k[x,y]` and `c` without `z³` term. -/
lemma exists_cone_U3 {F : MvPolynomial (Fin 4) k} (hF : F.IsHomogeneous 3) (h : SuppIn U3 F) :
    ∃ Q c, IsCone F Q c ∧ (∀ v : Fin 3 → k, eval v Q = eval ![v 0, v 1, 0] Q) ∧
      eval ![0, 0, 1] c = 0 := by
  have hs := supp_of_suppIn ⟨F, hF⟩ h
  obtain ⟨Q, c, hc, hQ, hc'⟩ := exists_cone_of_supp hF hs
    (hs.mono fun m hm => by simp [U3] at hm; omega)
  refine ⟨Q, c, hc, fun v => ?_, ?_⟩
  · rw [eval_eq', eval_eq']
    refine Finset.sum_congr rfl fun m hm => ?_
    have := hQ m (mem_support_iff.mp hm)
    have h2 : m 2 = 0 := by
      have e0 := mapDomain_castSucc m 0
      have e1 := mapDomain_castSucc m 1
      have e2 := mapDomain_castSucc m 2
      have e3 := mapDomain_three m
      simp only [U3, add_apply, e3] at this
      simp at this e0 e1 e2
      omega
    simp [Fin.prod_univ_three, h2]
  · have e : (![0, 0, 1] : Fin 3 → k) = Pi.single 2 1 := by funext i; fin_cases i <;> rfl
    rw [e, eval_single hc.hc]
    by_contra hne
    have := (hc' _ hne).2
    have e2 := mapDomain_castSucc (Finsupp.single 2 3) 2
    have e0 := mapDomain_castSucc (Finsupp.single 2 3) 0
    have e1 := mapDomain_castSucc (Finsupp.single 2 3) 1
    simp [U3] at this e0 e1 e2
end CubicGIT
