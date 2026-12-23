import GITCubicSurfaces.Combinatorial
import GITCubicSurfaces.Families.Support

/-!
# One family of each kind is enough

Blueprint items M3.3 to M3.5: Lemma `reduce` of the article and the normal forms of stability.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

lemma UpToCoords.trans {P Q : ℕ → ℕ → ℕ → ℕ → Prop} {f : CubicForm k}
    (h : ∀ h : CubicForm k, SuppIn P h.1 → UpToCoords Q h) (hf : UpToCoords P f) :
    UpToCoords Q f := by
  obtain ⟨g, hg, H⟩ := hf
  obtain ⟨g', hg', H'⟩ := h ⟨subst g f.1, subst_mem g f.2⟩ H
  refine ⟨g' * g, by rw [Matrix.det_mul]; exact mul_ne_zero hg' hg, ?_⟩
  rw [subst_mul]; exact H'

lemma suppIn_of_supp {P : ℕ → ℕ → ℕ → ℕ → Prop} {p : MvPolynomial (Fin 4) k}
    (h : Supp (fun m => P (m 0) (m 1) (m 2) (m 3)) p) : SuppIn P p := fun m hm => h m.1 hm

lemma supp_of_suppIn {P : ℕ → ℕ → ℕ → ℕ → Prop} (f : CubicForm k) (h : SuppIn P f.1) :
    Supp (fun m => m 0 + m 1 + m 2 + m 3 = 3 ∧ P (m 0) (m 1) (m 2) (m 3)) f.1 := fun m hm => by
  have hd := supp_homog f.2 m hm
  exact ⟨hd, h ⟨m, by rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]; exact hd⟩ hm⟩

/-- Quotient and remainder of the division by a variable. -/
lemma exists_div (i : Fin 4) {P : (Fin 4 →₀ ℕ) → Prop} {p : MvPolynomial (Fin 4) k}
    (h : Supp P p) : ∃ q r, p = X i * q + r ∧ Supp (fun m => P (m + Finsupp.single i 1)) q ∧
      Supp (fun m => P m ∧ m i = 0) r := by
  refine ⟨p.divMonomial (Finsupp.single i 1), p.modMonomial (Finsupp.single i 1),
    (divMonomial_add_modMonomial_single p i).symm, fun m hm => ?_, fun m hm => ?_⟩
  · rw [coeff_divMonomial] at hm
    rw [add_comm]; exact h _ hm
  · by_cases hle : Finsupp.single i 1 ≤ m
    · exact absurd (coeff_modMonomial_of_le p hle) hm
    · rw [coeff_modMonomial_of_not_le p hle] at hm
      refine ⟨h m hm, ?_⟩
      by_contra hi
      exact hle (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))

lemma homog_of_supp {p : MvPolynomial (Fin 4) k} {n : ℕ}
    (h : Supp (fun m => m 0 + m 1 + m 2 + m 3 = n) p) : p.IsHomogeneous n := by
  intro m hm
  rw [← h m hm]
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four]

/-- After a coordinate change whose `i`-th row is a zero of `q`, the coefficient of `x_i^n` is
zero. -/
lemma supp_ne_of_row {q : MvPolynomial (Fin 4) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (g : Matrix (Fin 4) (Fin 4) k) (i : Fin 4) (h : eval (g i) q = 0) :
    Supp (fun m => m ≠ Finsupp.single i n) (subst g q) := by
  rintro m hm rfl
  apply hm
  rw [← eval_single (subst_mem g hq) i, eval_subst, Matrix.single_one_vecMul]
  exact h

/-- Change of the variables `x_0, x_1`. -/
def blk01 (a b s t : k) : Matrix (Fin 4) (Fin 4) k := !![a, b, 0, 0; s, t, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
/-- Change of the variables `x_1, x_2`. -/
def blk12 (a b s t : k) : Matrix (Fin 4) (Fin 4) k := !![1, 0, 0, 0; 0, a, b, 0; 0, s, t, 0; 0, 0, 0, 1]
/-- Change of the variables `x_2, x_3`. -/
def blk23 (a b s t : k) : Matrix (Fin 4) (Fin 4) k := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, a, b; 0, 0, s, t]

lemma det_blk01 (a b s t : k) : (blk01 a b s t).det = a * t - b * s := by
  simp [blk01, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, sub_eq_add_neg]
lemma det_blk12 (a b s t : k) : (blk12 a b s t).det = a * t - b * s := by
  simp [blk12, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, sub_eq_add_neg]
lemma det_blk23 (a b s t : k) : (blk23 a b s t).det = a * t - b * s := by
  simp [blk23, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, sub_eq_add_neg]

lemma eq_single_of_fin4 {m : Fin 4 →₀ ℕ} {i : Fin 4} {n : ℕ} (h : ∀ j, m j = if j = i then n else 0) :
    m = Finsupp.single i n := by
  ext j; rw [h j, Finsupp.single_apply]

/-- Article Lemma `reduce`: `N₂` reduces to `N₁`. -/
lemma reduce_N2 [IsAlgClosed k] (f : CubicForm k) (h : SuppIn N2 f.1) : UpToCoords N1 f := by
  obtain ⟨q, c, hf, hq, hc⟩ := exists_div 3 (supp_of_suppIn f h)
  have hq2 : q.IsHomogeneous 2 := homog_of_supp (hq.mono fun m hm => by simp at hm; omega)
  obtain ⟨s, t, hst, hz⟩ := exists_zero_line hq2 two_ne_zero (Pi.single 0 1) (Pi.single 1 1)
  obtain ⟨a, b, hab⟩ := exists_complement hst
  let g := blk01 a b s t
  have hX : subst g (X 3) = X 3 := by simp [subst_X, g, blk01, Fin.sum_univ_four]
  refine ⟨g, by rw [det_blk01, hab]; exact one_ne_zero, suppIn_of_supp ?_⟩
  have h1 : Supp (fun m => ∀ i ∈ ({2, 3} : Set (Fin 4)), m i = 0) (subst g q) :=
    Supp.subst (hq.mono fun m hm => by simp [N2] at hm ⊢; omega)
      (by simp [g, blk01, Fin.forall_fin_succ])
  have h2 : Supp (fun m => m ≠ Finsupp.single 1 2) (subst g q) :=
    supp_ne_of_row hq2 g 1 (by
      convert hz using 3; funext i; fin_cases i <;> simp [g, blk01])
  have h3 : Supp (fun m => ∀ i ∈ ({3} : Set (Fin 4)), m i = 0) (subst g c) :=
    Supp.subst (hc.mono fun m hm => by simp at hm ⊢; omega)
      (by simp [g, blk01, Fin.forall_fin_succ])
  rw [hf, map_add, map_mul, hX]
  refine Supp.add (Supp.mul (supp_X 3) ((h1.and h2).and (supp_homog (subst_mem g hq2))) ?_)
    (h3.mono fun m hm => by simp [N1] at hm ⊢; omega)
  rintro _ m rfl ⟨⟨hm1, hm2⟩, hm3⟩
  simp at hm1
  have : m 0 ≠ 0 := fun h0 => hm2 (eq_single_of_fin4 fun j => by
    fin_cases j <;> simp <;> omega)
  simp [N1]; omega

/-- Article Lemma `reduce`: `N₃` reduces to `N₁`. -/
lemma reduce_N3 [IsAlgClosed k] (f : CubicForm k) (h : SuppIn N3 f.1) : UpToCoords N1 f := by
  obtain ⟨q, c, hf, hq, hc⟩ := exists_div 0 (supp_of_suppIn f h)
  have hq2 : q.IsHomogeneous 2 := homog_of_supp (hq.mono fun m hm => by simp at hm; omega)
  obtain ⟨s, t, hst, hz⟩ := exists_zero_line hq2 two_ne_zero (Pi.single 2 1) (Pi.single 3 1)
  obtain ⟨a, b, hab⟩ := exists_complement hst
  let g := blk23 a b s t
  have hX : subst g (X 0) = X 0 := by simp [subst_X, g, blk23, Fin.sum_univ_four]
  refine ⟨g, by rw [det_blk23, hab]; exact one_ne_zero, suppIn_of_supp ?_⟩
  have h2 : Supp (fun m => m ≠ Finsupp.single 3 2) (subst g q) :=
    supp_ne_of_row hq2 g 3 (by
      convert hz using 3; funext i; fin_cases i <;> simp [g, blk23])
  have h3 : Supp (fun m => ∀ i ∈ ({2, 3} : Set (Fin 4)), m i = 0) (subst g c) :=
    Supp.subst (hc.mono fun m hm => by simp [N3] at hm ⊢; omega)
      (by simp [g, blk23, Fin.forall_fin_succ])
  rw [hf, map_add, map_mul, hX]
  refine Supp.add (Supp.mul (supp_X 0) (h2.and (supp_homog (subst_mem g hq2))) ?_)
    (h3.mono fun m hm => by simp [N1] at hm ⊢; omega)
  rintro _ m rfl ⟨hm2, hm3⟩
  have : m 3 ≠ 2 := fun h0 => hm2 (eq_single_of_fin4 fun j => by
    fin_cases j <;> simp <;> omega)
  simp [N1]; omega

/-- Article Lemma `reduce`: `U₂` reduces to `U₃`. -/
lemma reduce_U2 [IsAlgClosed k] (f : CubicForm k) (h : SuppIn U2 f.1) : UpToCoords U3 f := by
  obtain ⟨q, c, hf, hq, hc⟩ := exists_div 3 (supp_of_suppIn f h)
  have hc3 : c.IsHomogeneous 3 := homog_of_supp (hc.mono fun m hm => hm.1.1)
  obtain ⟨s, t, hst, hz⟩ := exists_zero_line hc3 three_ne_zero (Pi.single 1 1) (Pi.single 2 1)
  obtain ⟨a, b, hab⟩ := exists_complement hst
  let g := blk12 a b s t
  have hX : subst g (X 3) = X 3 := by simp [subst_X, g, blk12, Fin.sum_univ_four]
  refine ⟨g, by rw [det_blk12, hab]; exact one_ne_zero, suppIn_of_supp ?_⟩
  have hq2 : q.IsHomogeneous 2 := homog_of_supp (hq.mono fun m hm => by simp at hm; omega)
  have h1 : Supp (fun m => ∀ i ∈ ({1, 2, 3} : Set (Fin 4)), m i = 0) (subst g q) :=
    Supp.subst (hq.mono fun m hm => by simp [U2] at hm ⊢; omega)
      (by simp [g, blk12, Fin.forall_fin_succ])
  have h2 : Supp (fun m => m ≠ Finsupp.single 2 3) (subst g c) :=
    supp_ne_of_row hc3 g 2 (by
      convert hz using 3; funext i; fin_cases i <;> simp [g, blk12])
  have h3 : Supp (fun m => ∀ i ∈ ({3} : Set (Fin 4)), m i = 0) (subst g c) :=
    Supp.subst (hc.mono fun m hm => by simp at hm ⊢; omega)
      (by simp [g, blk12, Fin.forall_fin_succ])
  rw [hf, map_add, map_mul, hX]
  refine Supp.add (Supp.mul (supp_X 3) (h1.and (supp_homog (subst_mem g hq2))) ?_)
    (((h2.and h3).and (supp_homog (subst_mem g hc3))).mono ?_)
  · rintro _ m rfl ⟨hm1, hm3⟩
    simp at hm1
    simp [U3]; omega
  · rintro m ⟨⟨hm2, hm1⟩, hm3⟩
    simp at hm1
    have : m 2 ≠ 3 := fun h0 => hm2 (eq_single_of_fin4 fun j => by
      fin_cases j <;> simp <;> omega)
    simp [U3]; omega

/-- Article Lemma `reduce`: `U₁` reduces to `U₃`. -/
lemma reduce_U1 [IsAlgClosed k] (f : CubicForm k) (h : SuppIn U1 f.1) : UpToCoords U3 f := by
  obtain ⟨q, c, hf, hq, hc⟩ := exists_div 0 (supp_of_suppIn f h)
  have hc0 : c = 0 := by
    ext m
    by_contra hm
    have := hc m (by simpa using hm)
    simp [U1] at this; omega
  rw [hc0, add_zero] at hf
  have hq2 : q.IsHomogeneous 2 := homog_of_supp (hq.mono fun m hm => by simp at hm; omega)
  obtain ⟨s, t, hst, hz⟩ := exists_zero_line hq2 two_ne_zero (Pi.single 2 1) (Pi.single 3 1)
  obtain ⟨a, b, hab⟩ := exists_complement hst
  let g := blk23 a b s t
  have hX : subst g (X 0) = X 0 := by simp [subst_X, g, blk23, Fin.sum_univ_four]
  have h2 : Supp (fun m => m ≠ Finsupp.single 3 2) (subst g q) :=
    supp_ne_of_row hq2 g 3 (by
      convert hz using 3; funext i; fin_cases i <;> simp [g, blk23])
  -- now remove the `zw` term
  obtain ⟨l, r, hl, hl1, hr1⟩ := exists_div 3 (h2.and (supp_homog (subst_mem g hq2)))
  have hlin : l.IsHomogeneous 1 := homog_of_supp (hl1.mono fun m hm => by simp at hm; omega)
  have hl3 : Supp (fun m => ∀ i ∈ ({3} : Set (Fin 4)), m i = 0) l := by
    refine (hl1.and (supp_homog hlin)).mono ?_
    rintro m ⟨⟨hm, -⟩, hm'⟩ i rfl
    by_contra h0
    refine hm (eq_single_of_fin4 fun j => ?_)
    fin_cases j <;> simp <;> omega
  obtain ⟨s', t', hst', hz'⟩ := exists_zero_line hlin one_ne_zero (Pi.single 1 1) (Pi.single 2 1)
  obtain ⟨a', b', hab'⟩ := exists_complement hst'
  let g' := blk12 a' b' s' t'
  have hX0 : subst g' (X 0) = X 0 := by simp [subst_X, g', blk12, Fin.sum_univ_four]
  have hX3 : subst g' (X 3) = X 3 := by simp [subst_X, g', blk12, Fin.sum_univ_four]
  have hr2 : r.IsHomogeneous 2 := homog_of_supp (hr1.mono fun m hm => hm.1.2)
  have k1 : Supp (fun m => m ≠ Finsupp.single 2 1) (subst g' l) :=
    supp_ne_of_row hlin g' 2 (by
      convert hz' using 3; funext i; fin_cases i <;> simp [g', blk12])
  have hg' : ∀ i ∈ ({3} : Set (Fin 4)), ∀ j ∉ ({3} : Set (Fin 4)), g' i j = 0 := by
    simp [g', blk12, Fin.forall_fin_succ]
  have k2 := hl3.subst hg'
  have k3 : Supp (fun m => ∀ i ∈ ({3} : Set (Fin 4)), m i = 0) (subst g' r) :=
    Supp.subst (hr1.mono fun m hm => by simp at hm ⊢; omega) hg'
  refine ⟨g' * g, ?_, suppIn_of_supp ?_⟩
  · rw [Matrix.det_mul, det_blk12, det_blk23, hab, hab', mul_one]; exact one_ne_zero
  rw [hf, subst_mul, AlgHom.comp_apply, map_mul, hX, hl, map_mul, map_add, map_mul, hX0, hX3]
  refine Supp.mul (supp_X 0) (Supp.add (P := fun m => m 2 + 5 * m 3 < 3 + 3 * m 0 + 3 * m 1)
    (Supp.mul (supp_X 3) ((k1.and k2).and (supp_homog (subst_mem g' hlin))) ?_)
    ((k3.and (supp_homog (subst_mem g' hr2))).mono ?_)) ?_
  · rintro _ m rfl ⟨⟨hm1, hm2⟩, hm3⟩
    simp at hm2
    have : m 2 ≠ 1 := fun h0 => hm1 (eq_single_of_fin4 fun j => by
      fin_cases j <;> simp <;> omega)
    simp; omega
  · rintro m ⟨hm1, hm2⟩
    simp at hm1; omega
  · rintro _ m rfl hm
    simp [U3]; omega

/-- **Normal form of non-stable forms**: only the family `N₁` is needed. Uses `hilbert_mumford`. -/
theorem not_stable_iff_N1 [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    ¬ Stable f ↔ UpToCoords N1 f := by
  have h := not_congr (stable_iff f hf)
  rw [h]
  constructor
  · intro H
    by_contra h1
    exact H ⟨h1, fun h2 => h1 (h2.trans reduce_N2), fun h3 => h1 (h3.trans reduce_N3)⟩
  · exact fun h1 H => H.1 h1

/-- **Normal form of unstable forms**: only the family `U₃` is needed. Uses `hilbert_mumford`. -/
theorem not_semistable_iff_U3 [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    ¬ Semistable f ↔ UpToCoords U3 f := by
  have h := not_congr (semistable_iff f hf)
  rw [h]
  constructor
  · intro H
    by_contra h1
    exact H ⟨fun h2 => h1 (h2.trans reduce_U1), fun h3 => h1 (h3.trans reduce_U2), h1⟩
  · exact fun h1 H => H.2.2 h1

end CubicGIT
