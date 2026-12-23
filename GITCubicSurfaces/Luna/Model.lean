import GITCubicSurfaces.Luna.ChartSmooth
import GITCubicSurfaces.Slice.Stabilizer

/-!
# The model `Y = GL₄ ×^𝐇 W_θ`

Blueprint M8.3. `𝐇` is the stabilizer `{c · hMat σ a}` of `[f₀]` in `GL₄`. The coordinate ring `ringB θ`
consists of the regular functions on `GL₄ × {θ ≠ 0}` that are constant on the orbits of `𝐇`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- Substitution on cubic forms, for any matrix. -/
noncomputable def glAct (g : Matrix (Fin 4) (Fin 4) k) (f : CubicForm k) : CubicForm k :=
  ⟨subst g f.1, subst_mem _ f.2⟩

lemma glAct_mul (g h : Matrix (Fin 4) (Fin 4) k) (f : CubicForm k) :
    glAct (g * h) f = glAct g (glAct h f) :=
  Subtype.ext (DFunLike.congr_fun (subst_mul g h) f.1)

lemma glAct_one (f : CubicForm k) : glAct 1 f = f :=
  Subtype.ext (DFunLike.congr_fun subst_one f.1)

lemma glAct_SL (g : SL(4, k)) (f : CubicForm k) : glAct (g : Matrix (Fin 4) (Fin 4) k) f = g • f := rfl

lemma glAct_smul (g : Matrix (Fin 4) (Fin 4) k) (c : k) (f : CubicForm k) :
    glAct g (c • f) = c • glAct g f := Subtype.ext (by simp [glAct])

lemma smul_glAct [Infinite k] (c : k) (g : Matrix (Fin 4) (Fin 4) k) (f : CubicForm k) :
    glAct (c • g) f = c ^ 3 • glAct g f :=
  Subtype.ext (by
    change subst (c • g) f.1 = c ^ 3 • subst g f.1
    rw [subst_smul_homog f.2, C_mul'])

lemma exists_SL [IsAlgClosed k] {g : Matrix (Fin 4) (Fin 4) k} (hg : g.det ≠ 0) :
    ∃ (c : k) (g₁ : SL(4, k)), c ≠ 0 ∧ c ^ 4 = g.det ∧ g = c • (g₁ : Matrix (Fin 4) (Fin 4) k) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq g.det (n := 4) (by norm_num)
  have hc0 : c ≠ 0 := by rintro rfl; exact hg (by rw [← hc]; simp)
  refine ⟨c, ⟨c⁻¹ • g, ?_⟩, hc0, hc, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, ← hc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 4 hc0)]
  · change g = c • c⁻¹ • g
    rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]

lemma evalAt_glAct [IsAlgClosed k] {d : ℕ} {I : MvPolynomial Mon3 k} (hI : I.IsHomogeneous d)
    (hinv : IsInvariant I) {g : Matrix (Fin 4) (Fin 4) k} (hg : g.det ≠ 0) (f : CubicForm k) :
    evalAt I (glAct g f) ^ 4 = g.det ^ (3 * d) * evalAt I f ^ 4 := by
  obtain ⟨c, g₁, hc, hd, hg'⟩ := exists_SL hg
  have : glAct g f = c ^ 3 • (g₁ • f) := by
    conv_lhs => rw [hg', smul_glAct]
    rfl
  rw [this, evalAt_smul hI, hinv, ← hd]; ring

lemma evalAt_glAct_ne [IsAlgClosed k] {d : ℕ} {I : MvPolynomial Mon3 k} (hI : I.IsHomogeneous d)
    (hinv : IsInvariant I) {g : Matrix (Fin 4) (Fin 4) k} (hg : g.det ≠ 0) {f : CubicForm k}
    (hf : evalAt I f ≠ 0) : evalAt I (glAct g f) ≠ 0 := by
  intro h
  have := evalAt_glAct hI hinv hg f
  rw [h, zero_pow (by norm_num)] at this
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hf) this.symm

/-! ### Points and functions -/

/-- Indices of the coordinates of `GL₄ × W`. -/
abbrev Idx := (Fin 4 × Fin 4) ⊕ (Fin 3 ⊕ Fin 3)

/-- The points of `GL₄ × {θ ≠ 0}`. -/
abbrev Yp (θ : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Type u :=
  {p : Matrix (Fin 4) (Fin 4) k × (Fin 3 ⊕ Fin 3 → k) // p.1.det ≠ 0 ∧ eval p.2 θ ≠ 0}

def cY (θ : MvPolynomial (Fin 3 ⊕ Fin 3) k) (p : Yp θ) : Idx → k :=
  Sum.elim (fun ij => p.1.1 ij.1 ij.2) p.1.2

variable (k) in
noncomputable def detP : MvPolynomial Idx k :=
  (Matrix.of fun i j => X (.inl (i, j)) : Matrix (Fin 4) (Fin 4) (MvPolynomial Idx k)).det

noncomputable def qY (θ : MvPolynomial (Fin 3 ⊕ Fin 3) k) : MvPolynomial Idx k :=
  detP k * rename .inr θ

variable {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k}

lemma eval_detP (z : Idx → k) : eval z (detP k) = (Matrix.of fun i j => z (.inl (i, j))).det := by
  rw [detP, RingHom.map_det]
  congr 1
  ext i j; simp

lemma eval_qY (z : Idx → k) : eval z (qY θ) =
    (Matrix.of fun i j => z (.inl (i, j))).det * eval (fun x => z (.inr x)) θ := by
  rw [qY, map_mul, eval_detP, eval_rename]; rfl

lemma eval_qY_pt (p : Yp θ) : eval (cY θ p) (qY θ) = p.1.1.det * eval p.1.2 θ := eval_qY _

lemma qY_ne (p : Yp θ) : eval (cY θ p) (qY θ) ≠ 0 := by
  rw [eval_qY_pt]; exact mul_ne_zero p.2.1 p.2.2

lemma qY_surj (z : Idx → k) (hz : eval z (qY θ) ≠ 0) : ∃ p, cY θ p = z := by
  rw [eval_qY] at hz
  refine ⟨⟨(Matrix.of fun i j => z (.inl (i, j)), fun x => z (.inr x)), left_ne_zero_of_mul hz,
    right_ne_zero_of_mul hz⟩, ?_⟩
  funext x; rcases x with x | x <;> rfl

/-- Functions on `GL₄ × {θ ≠ 0}`. -/
noncomputable abbrev ringC (θ : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Subalgebra k (Yp θ → k) :=
  fnAway (cY θ) (qY θ)

/-- `(g, s) ∼ (g', s')` if they are in the same orbit of `𝐇`. -/
def Rel (p p' : Matrix (Fin 4) (Fin 4) k × (Fin 3 ⊕ Fin 3 → k)) : Prop :=
  ∃ (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), d ≠ 0 ∧ ∏ i, a i = 1 ∧
    p.1 = p'.1 * (d • hMat σ a) ∧ p'.2 = sliceAct σ a p.2

/-- The coordinate ring of `Y`. -/
noncomputable def ringB (θ : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Subalgebra k (Yp θ → k) where
  carrier := {F | F ∈ ringC θ ∧ ∀ p p', Rel p.1 p'.1 → F p = F p'}
  mul_mem' := fun ha hb => ⟨Subalgebra.mul_mem _ ha.1 hb.1, fun p p' h => by
    rw [Pi.mul_apply, Pi.mul_apply, ha.2 p p' h, hb.2 p p' h]⟩
  add_mem' := fun ha hb => ⟨Subalgebra.add_mem _ ha.1 hb.1, fun p p' h => by
    rw [Pi.add_apply, Pi.add_apply, ha.2 p p' h, hb.2 p p' h]⟩
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun _ _ _ => rfl⟩

lemma ringB_le : ringB θ ≤ ringC θ := fun _ h => h.1

lemma entry_mem (i j : Fin 4) : (fun p : Yp θ => p.1.1 i j) ∈ ringC θ := by
  have := poly_mem (c := cY θ) (q := qY θ) (X (.inl (i, j)))
  simp only [eval_X] at this; exact this

lemma coord_mem (x : Fin 3 ⊕ Fin 3) : (fun p : Yp θ => p.1.2 x) ∈ ringC θ := by
  have := poly_mem (c := cY θ) (q := qY θ) (X (.inr x))
  simp only [eval_X] at this; exact this

lemma wpoly_mem (P : MvPolynomial (Fin 3 ⊕ Fin 3) k) : (fun p : Yp θ => eval p.1.2 P) ∈ ringC θ :=
  eval_mem (ringC θ) (fun p : Yp θ => p.1.2) (fun x => coord_mem x) P

lemma det_mem : (fun p : Yp θ => p.1.1.det) ∈ ringC θ := by
  have := poly_mem (c := cY θ) (q := qY θ) (detP k)
  simp only [eval_detP] at this; exact this

lemma detInv_mem : (fun p : Yp θ => (p.1.1.det)⁻¹) ∈ ringC θ := by
  have h := Subalgebra.mul_mem _ (inv_mem (c := cY θ) (q := qY θ) qY_ne) (wpoly_mem θ)
  convert h using 1
  funext p
  simp only [Pi.mul_apply, eval_qY_pt]
  rw [mul_inv, inv_mul_cancel_right₀ p.2.2]

lemma thetaInv_mem : (fun p : Yp θ => (eval p.1.2 θ)⁻¹) ∈ ringC θ := by
  have h := Subalgebra.mul_mem _ (inv_mem (c := cY θ) (q := qY θ) qY_ne) det_mem
  convert h using 1
  funext p
  simp only [Pi.mul_apply, eval_qY_pt]
  rw [mul_inv, mul_comm (p.1.1.det)⁻¹, inv_mul_cancel_right₀ p.2.1]

/-- Pulling functions on `Y` back along a map. -/
lemma ringC_comp {Z : Type u} {θ' : MvPolynomial (Fin 3 ⊕ Fin 3) k} (R : Subalgebra k (Z → k))
    (τ : Z → Yp θ') (h1 : ∀ i j, (fun x => (τ x).1.1 i j) ∈ R) (h2 : ∀ i, (fun x => (τ x).1.2 i) ∈ R)
    (h3 : (fun x => ((τ x).1.1.det)⁻¹) ∈ R) (h4 : (fun x => (eval (τ x).1.2 θ')⁻¹) ∈ R)
    {F : Yp θ' → k} (hF : F ∈ ringC θ') : (fun x => F (τ x)) ∈ R := by
  refine comp_mem R τ qY_ne (fun i => ?_) ?_ hF
  · rcases i with ⟨i, j⟩ | i
    · exact h1 i j
    · exact h2 i
  · simp only [eval_qY_pt, mul_inv]
    exact R.mul_mem h3 h4

/-! ### The action of `SL₄` -/

noncomputable instance : MulAction SL(4, k) (Yp θ) where
  smul g p := ⟨((g : Matrix (Fin 4) (Fin 4) k) * p.1.1, p.1.2), by
    rw [Matrix.det_mul, g.2, one_mul]; exact p.2.1, p.2.2⟩
  one_smul p := Subtype.ext (Prod.ext (one_mul p.1.1) rfl)
  mul_smul g h p := Subtype.ext (Prod.ext (Matrix.mul_assoc _ _ p.1.1) rfl)

lemma smul_fst (g : SL(4, k)) (p : Yp θ) : (g • p).1.1 = (g : Matrix (Fin 4) (Fin 4) k) * p.1.1 := rfl
lemma smul_snd (g : SL(4, k)) (p : Yp θ) : (g • p).1.2 = p.1.2 := rfl

lemma ringC_stable (g : SL(4, k)) (F : Yp θ → k) (hF : F ∈ ringC θ) :
    (fun x => F (g⁻¹ • x)) ∈ ringC θ := by
  refine ringC_comp _ (fun x => g⁻¹ • x) (fun i j => ?_) (fun i => ?_) ?_ ?_ hF
  · have : (fun x : Yp θ => (g⁻¹ • x).1.1 i j) =
        ∑ l, (fun x : Yp θ => (g⁻¹ : SL(4, k)).1 i l * x.1.1 l j) := by
      funext x; rw [smul_fst, Matrix.mul_apply, Finset.sum_apply]
    rw [this]
    exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (entry_mem l j)
  · simp only [smul_snd]; exact coord_mem i
  · have : (fun x : Yp θ => ((g⁻¹ • x).1.1.det)⁻¹) = fun x : Yp θ => (x.1.1.det)⁻¹ := by
      funext x; rw [smul_fst, Matrix.det_mul, (g⁻¹).2, one_mul]
    rw [this]; exact detInv_mem
  · simp only [smul_snd]; exact thetaInv_mem

lemma ringB_stable (g : SL(4, k)) (F : Yp θ → k) (hF : F ∈ ringB θ) :
    (fun x => F (g⁻¹ • x)) ∈ ringB θ := by
  refine ⟨ringC_stable g F hF.1, fun p p' ⟨d, σ, a, hd, ha, h1, h2⟩ => hF.2 _ _ ⟨d, σ, a, hd, ha, ?_, h2⟩⟩
  rw [smul_fst, smul_fst, h1, Matrix.mul_assoc]

noncomputable instance : MulSemiringAction SL(4, k) (ringB θ) := actOn _ ringB_stable

lemma ringB_smul_apply (g : SL(4, k)) (F : ringB θ) (x : Yp θ) : (g • F).1 x = F.1 (g⁻¹ • x) := rfl

instance : SMulCommClass SL(4, k) k (ringB θ) := ⟨fun _ _ _ => rfl⟩

end CubicGIT
