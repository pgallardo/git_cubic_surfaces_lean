import GITCubicSurfaces.Axioms
import GITCubicSurfaces.Families.Weights
import GITCubicSurfaces.OnePS.Limits

/-!
# Stability in terms of the maximal destabilized families

Blueprint items M2.4 and M2.5: Corollary `hmsupp` and Theorem `combinatorial` of the article.
The "only if" directions use the axiom `hilbert_mumford`; the "if" directions use no project axiom.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

lemma not_stable_of_supp [Infinite k] {f : CubicForm k} (g : SL(4, k)) (r : Fin 4 → ℤ)
    (hr : ∑ i, r i = 0) (hr0 : r ≠ 0)
    (H : ∀ m : Mon3, (g • f).1.coeff m.1 ≠ 0 → 0 ≤ weight r m) : ¬ Stable f := by
  obtain ⟨h, hh⟩ := exists_hasLimit_diag r hr (g • f) H
  have hne : ∃ t, (diagPS (k := k) r hr).toHom t ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hr0
    funext i
    refine eq_zero_of_zpow_eq_one (k := k) fun t => Units.ext ?_
    have := congrFun (congrFun (congrArg Subtype.val (hall t)) i) i
    change diagMat r t i i = (1 : Matrix (Fin 4) (Fin 4) k) i i at this
    simpa [diagMat] using this
  have hns : ¬ Stable (g • f) := not_stable_of_limit hne hh
  exact fun hs => hns (hs.of_sameOrbit ⟨g, 1, (one_smul _ _).symm⟩)

lemma not_semistable_of_supp [Infinite k] {f : CubicForm k} (g : SL(4, k)) (r : Fin 4 → ℤ)
    (hr : ∑ i, r i = 0)
    (H : ∀ m : Mon3, (g • f).1.coeff m.1 ≠ 0 → 0 < weight r m) : ¬ Semistable f := fun hs =>
  not_semistable_of_limit_zero (hasLimit_diag_zero r hr (g • f) H)
    (hs.of_sameOrbit ⟨g, 1, (one_smul _ _).symm⟩)

/-- Article Cor. `hmsupp`, the stable case. -/
theorem not_stable_iff_supp [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    ¬ Stable f ↔ ∃ (g : SL(4, k)) (r : Fin 4 → ℤ), Antitone r ∧ ∑ i, r i = 0 ∧ r ≠ 0 ∧
      ∀ m : Mon3, (g • f).1.coeff m.1 ≠ 0 → 0 ≤ weight r m := by
  refine ⟨fun hns => ?_, fun ⟨g, r, _, hr, hr0, H⟩ => not_stable_of_supp g r hr hr0 H⟩
  obtain ⟨ρ, ⟨t, ht⟩, h, hh⟩ := (hilbert_mumford k f hf).2 hns
  obtain ⟨g, r, hr, hanti, hg⟩ := ρ.exists_diagonal
  refine ⟨g, r, hanti, hr, ?_, fun m hm => nonneg_of_hasLimit_diag (hh.conj g hg) m hm⟩
  rintro rfl
  apply ht
  have := hg t
  rwa [diagPS_zero_toHom, mul_inv_eq_one, mul_eq_left] at this

/-- Article Cor. `hmsupp`, the semistable case. -/
theorem not_semistable_iff_supp [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    ¬ Semistable f ↔ ∃ (g : SL(4, k)) (r : Fin 4 → ℤ), Antitone r ∧ ∑ i, r i = 0 ∧ r ≠ 0 ∧
      ∀ m : Mon3, (g • f).1.coeff m.1 ≠ 0 → 0 < weight r m := by
  refine ⟨fun hns => ?_, fun ⟨g, r, _, hr, _, H⟩ => not_semistable_of_supp g r hr H⟩
  obtain ⟨ρ, hh⟩ := (hilbert_mumford k f hf).1 hns
  obtain ⟨g, r, hr, hanti, hg⟩ := ρ.exists_diagonal
  have hz : g • (0 : CubicForm k) = 0 := Subtype.ext (by rw [smul_val]; simp)
  have hh' := hh.conj g hg
  rw [hz] at hh'
  have hpos := pos_of_hasLimit_diag_zero hh'
  refine ⟨g, r, hanti, hr, ?_, hpos⟩
  rintro rfl
  -- a nonzero form has a monomial, whose weight would be `0`
  have hgf : g • f ≠ 0 := fun h => hf (by rw [← inv_smul_smul g f, h]; exact Subtype.ext (by
    rw [smul_val]; simp))
  apply hgf
  apply Subtype.ext
  ext a
  by_cases ha : a.degree = 3
  · by_contra hc
    have := hpos ⟨a, ha⟩ (by simpa using hc)
    simp [weight] at this
  · rw [(g • f).2.coeff_eq_zero ha]; simp

/-! ### The families up to coordinates -/

/-- Every monomial `x^a y^b z^c w^d` in the support of `f` satisfies `P a b c d`. -/
def SuppIn (P : ℕ → ℕ → ℕ → ℕ → Prop) (f : MvPolynomial (Fin 4) k) : Prop :=
  ∀ m : Mon3, f.coeff m.1 ≠ 0 → P (m.1 0) (m.1 1) (m.1 2) (m.1 3)

/-- `g · f` lies in the family `P` for some invertible matrix `g` (article, l. 315). -/
def UpToCoords (P : ℕ → ℕ → ℕ → ℕ → Prop) (f : CubicForm k) : Prop :=
  ∃ g : Matrix (Fin 4) (Fin 4) k, g.det ≠ 0 ∧ SuppIn P (subst g f.1)

lemma upToCoords_iff_sl [IsAlgClosed k] (P : ℕ → ℕ → ℕ → ℕ → Prop) (f : CubicForm k) :
    UpToCoords P f ↔ ∃ g : SL(4, k), SuppIn P (g • f).1 := by
  constructor
  · rintro ⟨g, hg, H⟩
    obtain ⟨g', a, hg'⟩ := exists_sl_of_isUnit g hg
    refine ⟨g', fun m hm => H m fun h0 => hm ?_⟩
    rw [hg' f, coeff_C_mul, h0, mul_zero]
  · rintro ⟨g, H⟩
    exact ⟨g, by rw [Matrix.SpecialLinearGroup.det_coe]; exact one_ne_zero, H⟩

lemma weight_eq_wt (r : Fin 4 → ℤ) (m : Mon3) :
    weight r m = wt r (m.1 0) (m.1 1) (m.1 2) (m.1 3) := by
  simp [weight, wt, Fin.sum_univ_four]

lemma mon3_sum (m : Mon3) : m.1 0 + m.1 1 + m.1 2 + m.1 3 = 3 := by
  have := m.2
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_four] at this

/-- Article Thm. `combinatorial`, first statement. -/
theorem stable_iff [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    Stable f ↔ ¬ UpToCoords N1 f ∧ ¬ UpToCoords N2 f ∧ ¬ UpToCoords N3 f := by
  rw [← not_iff_not]
  simp only [upToCoords_iff_sl, not_and_or, not_not]
  constructor
  · intro hns
    obtain ⟨g, r, hanti, hr, hr0, H⟩ := (not_stable_iff_supp f hf).mp hns
    have hmax := maxN r (hanti (by decide)) (hanti (by decide)) (hanti (by decide))
      (by rw [← hr, Fin.sum_univ_four]) hr0
    have conv : ∀ P : ℕ → ℕ → ℕ → ℕ → Prop,
        (∀ a b c d : ℕ, a + b + c + d = 3 → 0 ≤ wt r a b c d → P a b c d) →
        ∃ g : SL(4, k), SuppIn P (g • f).1 := fun P hP =>
      ⟨g, fun m hm => hP _ _ _ _ (mon3_sum m) (weight_eq_wt r m ▸ H m hm)⟩
    exact hmax.imp (conv _) (Or.imp (conv _) (conv _))
  · have conv : ∀ (P : ℕ → ℕ → ℕ → ℕ → Prop) (r : Fin 4 → ℤ), ∑ i, r i = 0 → r ≠ 0 →
        (∀ a b c d : ℕ, P a b c d → 0 ≤ wt r a b c d) →
        (∃ g : SL(4, k), SuppIn P (g • f).1) → ¬ Stable f := fun P r hr hr0 hP ⟨g, hg⟩ =>
      not_stable_of_supp g r hr hr0 fun m hm => weight_eq_wt r m ▸ hP _ _ _ _ (hg m hm)
    rintro (h | h | h)
    · exact conv N1 ![1, 0, 0, -1] (by decide) (by decide)
        (fun a b c d h => by simp [wt, N1] at *; omega) h
    · exact conv N2 ![1, 1, 0, -2] (by decide) (by decide)
        (fun a b c d h => by simp [wt, N2] at *; omega) h
    · exact conv N3 ![2, 0, -1, -1] (by decide) (by decide)
        (fun a b c d h => by simp [wt, N3] at *; omega) h

/-- Article Thm. `combinatorial`, second statement. -/
theorem semistable_iff [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    Semistable f ↔ ¬ UpToCoords U1 f ∧ ¬ UpToCoords U2 f ∧ ¬ UpToCoords U3 f := by
  rw [← not_iff_not]
  simp only [upToCoords_iff_sl, not_and_or, not_not]
  constructor
  · intro hns
    obtain ⟨g, r, hanti, hr, -, H⟩ := (not_semistable_iff_supp f hf).mp hns
    have hmax := maxU r (hanti (by decide)) (hanti (by decide)) (hanti (by decide))
      (by rw [← hr, Fin.sum_univ_four])
    have conv : ∀ P : ℕ → ℕ → ℕ → ℕ → Prop,
        (∀ a b c d : ℕ, a + b + c + d = 3 → 0 < wt r a b c d → P a b c d) →
        ∃ g : SL(4, k), SuppIn P (g • f).1 := fun P hP =>
      ⟨g, fun m hm => hP _ _ _ _ (mon3_sum m) (weight_eq_wt r m ▸ H m hm)⟩
    exact hmax.imp (conv _) (Or.imp (conv _) (conv _))
  · have conv : ∀ (P : ℕ → ℕ → ℕ → ℕ → Prop) (r : Fin 4 → ℤ), ∑ i, r i = 0 →
        (∀ a b c d : ℕ, P a b c d → 0 < wt r a b c d) →
        (∃ g : SL(4, k), SuppIn P (g • f).1) → ¬ Semistable f := fun P r hr hP ⟨g, hg⟩ =>
      not_semistable_of_supp g r hr fun m hm => weight_eq_wt r m ▸ hP _ _ _ _ (hg m hm)
    rintro (h | h | h)
    · exact conv U1 ![3, -1, -1, -1] (by decide)
        (fun a b c d h => by simp [wt, U1] at *; omega) h
    · exact conv U2 ![3, 1, 1, -5] (by decide)
        (fun a b c d h => by simp [wt, U2] at *; omega) h
    · exact conv U3 ![3, 3, -1, -5] (by decide)
        (fun a b c d h => by simp [wt, U3] at *; omega) h

end CubicGIT
