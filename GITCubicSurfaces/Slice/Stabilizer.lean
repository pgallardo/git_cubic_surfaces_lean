import GITCubicSurfaces.Defs.Slice
import GITCubicSurfaces.TheoremB

/-!
# Equivariance of the slice, and the stabilizer of `[f₀]`

Blueprint M7.2, M7.3 (article Lemma `stab`). No project axiom is used.
-/

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

lemma hMat_cast (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (i : Fin 4) (j : Fin 3) :
    hMat σ a i (Fin.castSucc j) = if i = (σ j).castSucc then a j else 0 := by
  unfold hMat; rw [Matrix.of_apply]; exact Fin.lastCases_castSucc ..
lemma hMat_last (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (i : Fin 4) :
    hMat σ a i 3 = if i = 3 then 1 else 0 := by
  unfold hMat; rw [Matrix.of_apply]; exact Fin.lastCases_last ..
lemma subst_hMat_cast (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (j : Fin 3) :
    subst (hMat σ a) (X (Fin.castSucc j)) = C (a j) * X (σ j).castSucc := by
  rw [subst_X]
  simp only [hMat_cast, apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
lemma subst_hMat_last (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) :
    subst (hMat σ a) (X 3) = X 3 := by
  rw [subst_X]
  simp only [hMat_last, apply_ite C, map_zero, map_one, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private lemma ringId {R : Type*} [CommRing R] (a u v x w : R) :
    u * (a * x) ^ 3 + v * ((a * x) ^ 2 * w) = a ^ 3 * u * x ^ 3 + a ^ 2 * v * (x ^ 2 * w) := by ring
private lemma aux (φ : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k) (σ : Equiv.Perm (Fin 3))
    (a u v : Fin 3 → k) (ha : ∏ i, a i = 1)
    (h3 : φ (X 3) = X 3) (hj : ∀ j : Fin 3, φ (X (Fin.castSucc j)) = C (a j) * X (σ j).castSucc) :
    φ (∏ j : Fin 3, X (Fin.castSucc j) + X 3 ^ 3 +
        ∑ i : Fin 3, (C (u i) * X (Fin.castSucc i) ^ 3 + C (v i) * (X (Fin.castSucc i) ^ 2 * X 3))) =
      ∏ j : Fin 3, X (Fin.castSucc j) + X 3 ^ 3 +
        ∑ i : Fin 3, (C (a (σ.symm i) ^ 3 * u (σ.symm i)) * X (Fin.castSucc i) ^ 3 +
          C (a (σ.symm i) ^ 2 * v (σ.symm i)) * (X (Fin.castSucc i) ^ 2 * X 3)) := by
  have hC : ∀ c : k, φ (C c) = C c := fun c => φ.commutes c
  have hp : ∏ j : Fin 3, (C (a j) * X (σ j).castSucc : MvPolynomial (Fin 4) k) =
      ∏ j : Fin 3, X (Fin.castSucc j) := by
    rw [Finset.prod_mul_distrib, ← map_prod, ha, map_one, one_mul]
    exact Equiv.prod_comp σ (fun i => (X (Fin.castSucc i) : MvPolynomial (Fin 4) k))
  have hs := Equiv.sum_comp σ (fun i => (C (a (σ.symm i) ^ 3 * u (σ.symm i)) * X (Fin.castSucc i) ^ 3 +
          C (a (σ.symm i) ^ 2 * v (σ.symm i)) * (X (Fin.castSucc i) ^ 2 * X 3) : MvPolynomial (Fin 4) k))
  rw [← hs]
  simp only [map_add, map_mul, map_pow, map_prod, map_sum, h3, hj, hC, hp, Equiv.symm_apply_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  exact ringId _ _ _ _ _

/-- `s ↦ F_s` is `H`-equivariant. -/
theorem slice_equivariant (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1)
    (s : Fin 3 ⊕ Fin 3 → k) :
    subst (hMat σ a) (sliceForm (fun i => s (.inl i)) (fun i => s (.inr i))).1 =
      (sliceForm (fun i => sliceAct σ a s (.inl i)) (fun i => sliceAct σ a s (.inr i))).1 := by
  have e3 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) k) = ∏ j : Fin 3, X (Fin.castSucc j) := by
    rw [Fin.prod_univ_three, show Fin.castSucc (0 : Fin 3) = 0 from rfl,
      show Fin.castSucc (1 : Fin 3) = 1 from rfl, show Fin.castSucc (2 : Fin 3) = 2 from rfl]
  have h1 := subst_hMat_last σ a
  have h2 := subst_hMat_cast σ a
  generalize subst (hMat σ a) = φ at h1 h2 ⊢
  have := aux φ σ a (fun i => s (.inl i)) (fun i => s (.inr i)) ha h1 h2
  rw [← e3] at this
  exact this

lemma sliceForm_zero : sliceForm (0 : Fin 3 → k) 0 = f₀ := by
  apply Subtype.ext; simp [sliceForm, f₀]

lemma subst_hMat_f₀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1) :
    subst (hMat σ a) (f₀ : CubicForm k).1 = (f₀ : CubicForm k).1 := by
  have h := slice_equivariant σ a ha 0
  have h1 : (fun i => sliceAct σ a (0 : Fin 3 ⊕ Fin 3 → k) (.inl i)) = 0 := by
    funext i; simp [sliceAct]
  have h2 : (fun i => sliceAct σ a (0 : Fin 3 ⊕ Fin 3 → k) (.inr i)) = 0 := by
    funext i; simp [sliceAct]
  rw [h1, h2] at h
  change subst (hMat σ a) (sliceForm (0 : Fin 3 → k) 0).1 = _ at h
  rwa [sliceForm_zero] at h

lemma subst_smul_homog [Infinite k] {F : MvPolynomial (Fin 4) k} {n : ℕ} (hF : F.IsHomogeneous n)
    (d : k) (g : Matrix (Fin 4) (Fin 4) k) : subst (d • g) F = C (d ^ n) * subst g F := by
  apply MvPolynomial.funext
  intro p
  rw [map_mul, eval_C, eval_subst, eval_subst, Matrix.vecMul_smul, hF.eval_smul]

/-- The polynomial identity behind Lemma `stab`. -/
lemma stab_identity {a α : Fin 3 → k} {c d : k} (hc : c ≠ 0)
    (H : ∀ (q : Fin 3 → k) (t : k), (a 0 * q 0 + α 0 * t) * (a 1 * q 1 + α 1 * t) *
      (a 2 * q 2 + α 2 * t) + (d * t) ^ 3 = c * (q 0 * q 1 * q 2 + t ^ 3)) :
    α = 0 ∧ a 0 * a 1 * a 2 = c ∧ d ^ 3 = c := by
  have h1 := H ![1, 1, 1] 0
  simp only [Matrix.cons_val] at h1
  have ha : a 0 * a 1 * a 2 = c := by linear_combination h1
  have e000 := H ![0, 0, 0] 1
  have e100 := H ![1, 0, 0] 1
  have e010 := H ![0, 1, 0] 1
  have e001 := H ![0, 0, 1] 1
  have e110 := H ![1, 1, 0] 1
  have e101 := H ![1, 0, 1] 1
  have e011 := H ![0, 1, 1] 1
  simp only [Matrix.cons_val] at e000 e100 e010 e001 e110 e101 e011
  have h : (a 0 ≠ 0 ∧ a 1 ≠ 0) ∧ a 2 ≠ 0 := by
    rw [← ha] at hc
    exact ⟨mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hc).1, (mul_ne_zero_iff.mp hc).2⟩
  have z2 : α 2 = 0 := by
    have : a 0 * a 1 * α 2 = 0 := by linear_combination e110 - e100 - e010 + e000
    simpa [h.1.1, h.1.2] using this
  have z1 : α 1 = 0 := by
    have : a 0 * a 2 * α 1 = 0 := by linear_combination e101 - e100 - e001 + e000
    simpa [h.1.1, h.2] using this
  have z0 : α 0 = 0 := by
    have : a 1 * a 2 * α 0 = 0 := by linear_combination e011 - e010 - e001 + e000
    simpa [h.1.2, h.2] using this
  refine ⟨by funext i; fin_cases i <;> assumption, ha, ?_⟩
  rw [z0] at e000; linear_combination e000

/-- Lemma `stab`: the stabilizer of `[f₀]` in `PGL₄` is `T ⋊ S₃`. -/
theorem thmC_stab [IsAlgClosed k] [CharZero k] (g : Matrix (Fin 4) (Fin 4) k) (hg : IsUnit g.det) :
    (∃ c : k, c ≠ 0 ∧ subst g (f₀ : CubicForm k).1 = C c * (f₀ : CubicForm k).1) ↔
      ∃ (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), d ≠ 0 ∧ ∏ i, a i = 1 ∧
        g = d • hMat σ a := by
  constructor
  · rintro ⟨c, hc, h⟩
    have hdet : g.det ≠ 0 := hg.ne_zero
    -- the rows of `g` are singular points
    have hrow : ∀ i : Fin 3, ∃ (j : Fin 3) (r : k), r ≠ 0 ∧ g i.castSucc = r • Pi.single j.castSucc 1 := by
      intro i
      have h1 : SingularAt (⟨subst g (f₀ : CubicForm k).1, subst_mem g f₀.2⟩ : CubicForm k)
          (Pi.single i.castSucc 1) := by
        obtain ⟨h0, h1, h2⟩ := (f₀_singular_iff (k := k) (Pi.single i.castSucc 1)).mpr
          ⟨i, 1, one_ne_zero, (one_smul _ _).symm⟩
        refine ⟨h0, ?_, fun j => ?_⟩
        · change eval _ (subst g (f₀ : CubicForm k).1) = 0
          rw [h, map_mul, h1, mul_zero]
        · change eval _ (pderiv j (subst g (f₀ : CubicForm k).1)) = 0
          rw [h, pderiv_C_mul, map_mul, h2, mul_zero]
      have h2 := singularAt_of_subst (f := f₀) hdet rfl h1
      rw [Matrix.single_one_vecMul] at h2
      exact (f₀_singular_iff _).mp h2
    choose τ r hr hτ using hrow
    have hinj : Function.Injective τ := by
      intro i j hij
      by_contra hne
      apply hdet
      refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨r j • Pi.single i.castSucc 1 - r i • Pi.single j.castSucc 1, ?_, ?_⟩
      · intro h0
        have := congrFun h0 i.castSucc
        simp [hne, hr j] at this
      · rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul,
          Matrix.single_one_vecMul]
        change r j • g i.castSucc - r i • g j.castSucc = 0
        rw [hτ, hτ, hij, smul_smul, smul_smul, mul_comm, sub_self]
    let τ' : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
    let σ := τ'.symm
    have hστ : ∀ i j, i = σ j ↔ τ i = j := fun i j => (Equiv.eq_symm_apply τ').trans Iff.rfl
    have g3 : ∀ i : Fin 3, g i.castSucc 3 = 0 := fun i => by
      have h0 : (Pi.single (τ i).castSucc 1 : Fin 4 → k) 3 = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne' _
      rw [hτ, Pi.smul_apply, h0, smul_zero]
    have gc : ∀ i j : Fin 3, g i.castSucc j.castSucc = if i = σ j then r (σ j) else 0 := fun i j => by
      by_cases hij : i = σ j
      · rw [ite_eq_left hij, hτ, (hστ i j).mp hij, ← hij]; simp
      · have : j ≠ τ i := fun e => hij ((hστ i j).mpr e.symm)
        rw [ite_eq_right hij, hτ, Pi.smul_apply, Pi.single_eq_of_ne
          (fun e => this (Fin.castSucc_injective 3 e)), smul_zero]
    have key := stab_identity (a := fun j => r (σ j)) (α := fun j => g 3 j.castSucc) (c := c)
      (d := g 3 3) hc (fun q t => by
        have h1 := congrArg (eval (Fin.snoc (fun i => q (τ i)) t : Fin 4 → k)) h
        rw [eval_subst, map_mul, eval_C] at h1
        have hv3 : ((Fin.snoc (fun i => q (τ i)) t : Fin 4 → k) ᵥ* g) 3 = g 3 3 * t := by
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, g3,
            mul_zero, Finset.sum_const_zero, zero_add]
          change (Fin.snoc (fun i => q (τ i)) t : Fin 4 → k) (Fin.last 3) * g 3 3 = _
          rw [Fin.snoc_last, mul_comm]
        have hvj : ∀ j : Fin 3, ((Fin.snoc (fun i => q (τ i)) t : Fin 4 → k) ᵥ* g) j.castSucc =
            r (σ j) * q j + g 3 j.castSucc * t := fun j => by
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc (n := 3), Fin.snoc_castSucc,
            Fin.snoc_last, gc, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [(hστ (σ j) j).mp rfl]
          change _ + t * g 3 j.castSucc = _
          ring
        have w0 := hvj 0
        have w1 := hvj 1
        have w2 := hvj 2
        have hp : ∏ i, q (τ i) = q 0 * q 1 * q 2 := by
          rw [← Fin.prod_univ_three]; exact Equiv.prod_comp τ' q
        rw [Fin.prod_univ_three] at hp
        have e : ∀ x : Fin 4 → k, eval x (f₀ : CubicForm k).1 = x (Fin.castSucc 0) *
            x (Fin.castSucc 1) * x (Fin.castSucc 2) + x 3 ^ 3 := fun x => by simp [f₀]
        rw [e, e, w0, w1, w2, hv3] at h1
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, ← hp]
        change _ = c * (_ + t ^ 3)
        rfl)
    obtain ⟨hα, hprod, hd⟩ := key
    have hd0 : g 3 3 ≠ 0 := fun e => hc (by rw [← hd, e]; ring)
    refine ⟨g 3 3, σ, fun j => r (σ j) / g 3 3, hd0, ?_, ?_⟩
    · rw [Fin.prod_univ_three]
      field_simp
      rw [hprod, hd]
    · ext i j
      rw [Matrix.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · change g i 3 = _ * hMat _ _ i 3
        rw [hMat_last]
        refine Fin.lastCases ?_ (fun i => ?_) i
        · change g 3 3 = _ * (if (3 : Fin 4) = 3 then 1 else 0); simp
        · have h0 : (if i.castSucc = (3 : Fin 4) then (1 : k) else 0) = 0 :=
            ite_eq_right (Fin.castSucc_lt_last i).ne
          rw [g3, h0, mul_zero]
      · rw [hMat_cast]
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [ite_eq_right (Fin.castSucc_lt_last _).ne', mul_zero]
          exact congrFun hα j
        · rw [gc]
          by_cases hij : i = σ j
          · rw [ite_eq_left hij, ite_eq_left (congrArg _ hij)]; field_simp
          · rw [ite_eq_right hij, ite_eq_right (fun e => hij (Fin.castSucc_injective 3 e)), mul_zero]
  · rintro ⟨d, σ, a, hd, ha, rfl⟩
    exact ⟨d ^ 3, pow_ne_zero 3 hd, by rw [subst_smul_homog f₀.2, subst_hMat_f₀ σ a ha]⟩

end CubicGIT
