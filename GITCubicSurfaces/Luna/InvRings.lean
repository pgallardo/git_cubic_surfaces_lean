import GITCubicSurfaces.Luna.Square
import GITCubicSurfaces.Defs.Chart

/-!
# The rings of invariants

Blueprint M8.6. The invariants of the chart ring are `chartRing d I`, those of `ringB θ` are `k[W]^H_θ`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-! ### `A^G = chartRing d I` -/

lemma chartEval_eq {d : ℕ} {I : MvPolynomial Mon3 k} {f : CubicForm k} (hI : evalAt I f ≠ 0)
    (x : chartRing d I) {n : ℕ} {P : MvPolynomial Mon3 k}
    (h : x.1 * algebraMap _ _ I ^ n = algebraMap _ _ P) : chartEval d I f hI x * evalAt I f ^ n = evalAt P f := by
  let l : Localization.Away I →+* k := IsLocalization.Away.lift I
    (g := eval fun m : Mon3 => f.1.coeff m.1) (isUnit_iff_ne_zero.mpr hI)
  have hl : ∀ Q, l (algebraMap _ _ Q) = evalAt Q f := fun Q => IsLocalization.Away.lift_eq I _ Q
  have := congrArg l h
  rw [map_mul, map_pow, hl, hl] at this
  exact this

/-- Elements of the chart ring are quotients `P / Iⁿ`. -/
lemma chartRing_exists {d : ℕ} {I : MvPolynomial Mon3 k} (hI : I.IsHomogeneous d) (hinv : IsInvariant I)
    (x : chartRing d I) : ∃ (n : ℕ) (P : MvPolynomial Mon3 k), P.IsHomogeneous (n * d) ∧
      IsInvariant P ∧ x.1 * algebraMap _ _ I ^ n = algebraMap _ _ P := by
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact ⟨0, C r, by simpa using isHomogeneous_C _ r, fun g f => by simp [evalAt], by
      rw [pow_zero, mul_one]
      exact IsScalarTower.algebraMap_apply k (MvPolynomial Mon3 k) (Localization.Away I) r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, P, hP, hPi, h⟩ := hx
    obtain ⟨m, Q, hQ, hQi, h'⟩ := hy
    refine ⟨n + m, P * I ^ m + Q * I ^ n, ?_, ?_, ?_⟩
    · rw [add_mul]
      refine .add (hP.mul (by simpa [mul_comm] using hI.pow m)) ?_
      rw [add_comm]; exact hQ.mul (by simpa [mul_comm] using hI.pow n)
    · intro g f
      have e1 := hPi g f; have e2 := hQi g f; have e3 := hinv g f
      simp only [evalAt] at e1 e2 e3 ⊢
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_add, map_mul, map_mul, map_pow, map_pow, e1, e2, e3]
    · change (x + y) * _ = _
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h, ← h']; ring
  | mul x y _ _ hx hy =>
    obtain ⟨n, P, hP, hPi, h⟩ := hx
    obtain ⟨m, Q, hQ, hQi, h'⟩ := hy
    refine ⟨n + m, P * Q, by rw [add_mul]; exact hP.mul hQ, fun g f => ?_, ?_⟩
    · have e1 := hPi g f; have e2 := hQi g f
      simp only [evalAt] at e1 e2 ⊢
      rw [map_mul, map_mul, e1, e2]
    · change (x * y) * _ = _
      rw [map_mul, ← h, ← h']; ring

section Chart
variable (D : ChartData k)

/-- Elements of the chart ring as invariant functions. -/
noncomputable def κ : chartRing D.d D.I →+* FixedPoints.subalgebra k D.ringA SL(4, k) where
  toFun x := ⟨⟨fun f => chartEval D.d D.I f.1 f.2 x, by
      obtain ⟨n, P, hP, -, h⟩ := chartRing_exists D.hI D.hinv x
      exact ⟨n, P, hP, fun f => chartEval_eq f.2 x h⟩⟩, fun g => by
      obtain ⟨n, P, hP, hPi, h⟩ := chartRing_exists D.hI D.hinv x
      apply Subtype.ext; funext f
      change chartEval D.d D.I (g⁻¹ • f).1 (g⁻¹ • f).2 x = chartEval D.d D.I f.1 f.2 x
      have h1 := chartEval_eq (g⁻¹ • f).2 x h
      have h2 := chartEval_eq f.2 x h
      have h3 : evalAt D.I (g⁻¹ • f).1 = evalAt D.I f.1 := D.hinv _ _
      have h4 : evalAt P (g⁻¹ • f).1 = evalAt P f.1 := hPi _ _
      rw [h3, h4, ← h2] at h1
      exact mul_right_cancel₀ (pow_ne_zero n f.2) h1⟩
  map_one' := Subtype.ext (Subtype.ext (_root_.funext fun f => map_one _))
  map_zero' := Subtype.ext (Subtype.ext (_root_.funext fun f => map_zero _))
  map_add' x y := Subtype.ext (Subtype.ext (_root_.funext fun f => RingHom.map_add _ x y))
  map_mul' x y := Subtype.ext (Subtype.ext (_root_.funext fun f => map_mul _ x y))

lemma κ_apply (x : chartRing D.d D.I) (f : D.XI) : (κ D x).1.1 f = chartEval D.d D.I f.1 f.2 x := rfl

variable [CharZero k]

lemma I_ne_zero : D.I ≠ 0 := fun h => D.h₀ (by rw [h]; simp [evalAt])

lemma κ_bijective : Function.Bijective (κ D) := by
  constructor
  · intro x₁ x₂ hx₁₂
    rw [← sub_eq_zero]
    have hx : ∀ f : D.XI, chartEval D.d D.I f.1 f.2 (x₁ - x₂) = 0 := fun f => by
      rw [RingHom.map_sub, sub_eq_zero]
      exact congrFun (congrArg (fun a => a.1.1) hx₁₂) f
    generalize x₁ - x₂ = x at hx ⊢
    obtain ⟨n, P, hP, -, h⟩ := chartRing_exists D.hI D.hinv x
    have h1 : P * D.I = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [map_mul, map_zero, mul_eq_zero]
      by_cases hz : eval z D.I = 0
      · right; exact hz
      · left
        have hf : evalAt D.I (formOf z) = eval z D.I := by
          change eval (coeffs (formOf z)) _ = _; rw [coeffs_formOf]
        have hf' : evalAt P (formOf z) = eval z P := by
          change eval (coeffs (formOf z)) _ = _; rw [coeffs_formOf]
        have h2 := chartEval_eq (by rw [hf]; exact hz) x h
        have h3 : chartEval D.d D.I (formOf z) (by rw [hf]; exact hz) x = 0 :=
          hx ⟨formOf z, by rw [hf]; exact hz⟩
        rw [← hf', ← h2, h3, zero_mul]
    have h2 : P = 0 := (mul_eq_zero.mp h1).resolve_right (I_ne_zero D)
    rw [h2, map_zero] at h
    have hu : IsUnit (algebraMap _ (Localization.Away D.I) D.I ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit D.I).pow n
    exact Subtype.ext (hu.mul_left_eq_zero.mp h)
  · intro a
    obtain ⟨n, P, hP, h⟩ := a.1.2
    have hPi : IsInvariant (P * D.I) := by
      intro g f
      have e3 := D.hinv g f
      have hm : ∀ f, evalAt (P * D.I) f = evalAt P f * evalAt D.I f := fun f => map_mul _ _ _
      rw [hm, hm, e3]
      by_cases hf : evalAt D.I f = 0
      · rw [hf, mul_zero, mul_zero]
      · congr 1
        have h1 := h ⟨f, hf⟩
        have h2 := h (g • ⟨f, hf⟩)
        have h3 := congrFun (congrArg Subtype.val (a.2 g⁻¹)) ⟨f, hf⟩
        change a.1.1 ((g⁻¹)⁻¹ • ⟨f, hf⟩) = a.1.1 ⟨f, hf⟩ at h3
        rw [inv_inv] at h3
        rw [h3] at h2
        change a.1.1 ⟨f, hf⟩ * evalAt D.I (g • f) ^ n = evalAt P (g • f) at h2
        rw [← h2, ← h1, e3]
    have hu : IsUnit (algebraMap _ (Localization.Away D.I) D.I ^ (n + 1)) :=
      (IsLocalization.Away.algebraMap_isUnit D.I).pow _
    let x₀ : Localization.Away D.I := algebraMap _ _ (P * D.I) * ↑(hu.unit⁻¹)
    have hx₀ : x₀ * algebraMap _ _ D.I ^ (n + 1) = algebraMap _ _ (P * D.I) := by
      rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
    have hx : x₀ ∈ chartRing D.d D.I := Algebra.subset_adjoin ⟨n + 1, P * D.I, by
      rw [add_mul, one_mul]; exact hP.mul D.hI, hPi, hx₀⟩
    refine ⟨⟨x₀, hx⟩, Subtype.ext (Subtype.ext (_root_.funext fun f => ?_))⟩
    have h1 := chartEval_eq f.2 ⟨x₀, hx⟩ hx₀
    rw [κ_apply]
    refine mul_right_cancel₀ (pow_ne_zero (n + 1) f.2) (h1.trans ?_)
    rw [pow_succ, ← mul_assoc, h]; exact map_mul _ _ _
end Chart

/-! ### `B^G = k[W]^H_θ` -/

section SliceInv
variable {θ : MvPolynomial (Fin 3 ⊕ Fin 3) k}

noncomputable instance instCommRingBG : CommRing (FixedPoints.subalgebra k (ringB θ) SL(4, k)) :=
  Subalgebra.toCommRing _
noncomputable instance instCommSemiringBG : CommSemiring (FixedPoints.subalgebra k (ringB θ) SL(4, k)) :=
  (instCommRingBG (θ := θ)).toCommSemiring
noncomputable instance instSemiringBG : Semiring (FixedPoints.subalgebra k (ringB θ) SL(4, k)) :=
  (instCommSemiringBG (θ := θ)).toSemiring

variable (θ) in
/-- An invariant polynomial on `W` as an invariant function on `Y`. -/
noncomputable def jB : invAlg k →ₐ[k] FixedPoints.subalgebra k (ringB θ) SL(4, k) :=
  AlgHom.mk' ⟨⟨⟨fun P => ⟨⟨fun p => eval p.1.2 P.1, wpoly_mem _, fun p p' h => theta_rel P.2 h⟩, fun g => rfl⟩,
    Subtype.ext (Subtype.ext (_root_.funext fun p => map_one _))⟩,
    fun P Q => Subtype.ext (Subtype.ext (_root_.funext fun p => map_mul _ _ _))⟩,
    Subtype.ext (Subtype.ext (_root_.funext fun p => map_zero _)),
    fun P Q => Subtype.ext (Subtype.ext (_root_.funext fun p => map_add _ _ _))⟩
    fun r P => Subtype.ext (Subtype.ext (_root_.funext fun p => smul_eval _ _ _))

lemma jB_apply (P : invAlg k) (p : Yp θ) : (jB θ P).1.1 p = eval p.1.2 P.1 := rfl

variable [CharZero k] [IsAlgClosed k]

/-- `(1, s)`. -/
def ptY (s : Fin 3 ⊕ Fin 3 → k) (h : eval s θ ≠ 0) : Yp θ := ⟨(1, s), by simp, h⟩

lemma BG_apply (F : FixedPoints.subalgebra k (ringB θ) SL(4, k)) (p : Yp θ) :
    F.1.1 p = F.1.1 (ptY p.1.2 p.2.2) := by
  obtain ⟨c, g, hc, -, hg⟩ := exists_SL p.2.1
  have h1 := congrFun (congrArg Subtype.val (F.2 g⁻¹)) (ptY p.1.2 p.2.2)
  change F.1.1 ((g⁻¹)⁻¹ • ptY p.1.2 p.2.2) = F.1.1 (ptY p.1.2 p.2.2) at h1
  rw [← h1, inv_inv]
  refine F.1.2.2 _ _ ⟨c, 1, 1, hc, by simp, ?_, ?_⟩
  · change p.1.1 = (g : Matrix (Fin 4) (Fin 4) k) * 1 * _
    rw [hMat_one, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, ← hg]
  · change p.1.2 = sliceAct 1 1 p.1.2
    rw [← tact_eq_sliceAct]; funext x; rcases x with i | i <;> simp [tact]

/-- An invariant function times a power of `θ` is an invariant polynomial. -/
lemma BG_exists (hθ : HInvariant θ) (F : FixedPoints.subalgebra k (ringB θ) SL(4, k)) :
    ∃ (n : ℕ) (P : invAlg k), F * jB θ ⟨θ, hθ⟩ ^ n = jB θ P := by
  obtain ⟨n, P, hP⟩ := F.1.2.1
  let P₁ : MvPolynomial (Fin 3 ⊕ Fin 3) k :=
    aeval (Sum.elim (fun ij : Fin 4 × Fin 4 => C ((1 : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)) X) P
  have h1 : ∀ s (hs : eval s θ ≠ 0), F.1.1 (ptY s hs) * eval s θ ^ n = eval s P₁ := by
    intro s hs
    have h2 := hP (ptY s hs)
    rw [eval_qY_pt] at h2
    change F.1.1 (ptY s hs) * ((1 : Matrix (Fin 4) (Fin 4) k).det * eval s θ) ^ n = _ at h2
    rw [Matrix.det_one, one_mul] at h2
    rw [h2, ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, comp_aeval_apply]
    congr 2
    funext x; rcases x with x | x <;> simp [ptY, cY]
  have hinv : HInvariant (θ * P₁) := by
    intro σ a ha s
    rw [map_mul, map_mul, hθ σ a ha s]
    by_cases hs : eval s θ = 0
    · rw [hs, zero_mul, zero_mul]
    · have hs' : eval (sliceAct σ a s) θ ≠ 0 := by rwa [hθ σ a ha s]
      rw [← h1 s hs, ← h1 _ hs', hθ σ a ha s]
      congr 2
      -- `(1, σ a s) ∼ (hMat, s)`
      have h3 := BG_apply F ⟨(hMat σ a, s), by
        have := det_dhMat_sq (1 : k) σ a ha
        rw [one_smul, one_pow] at this
        intro h; rw [h] at this; simp at this, hs⟩
      rw [← show F.1.1 _ = F.1.1 (ptY s hs) from h3]
      refine (F.1.2.2 _ _ ⟨1, σ, a, one_ne_zero, ha, ?_, rfl⟩).symm
      change hMat σ a = 1 * _
      rw [one_smul, Matrix.one_mul]
  refine ⟨n + 1, ⟨θ * P₁, hinv⟩, Subtype.ext (Subtype.ext (_root_.funext fun p => ?_))⟩
  change F.1.1 p * eval p.1.2 θ ^ (n + 1) = eval p.1.2 (θ * P₁)
  rw [BG_apply, map_mul, ← h1 _ p.2.2]; ring

lemma jB_isUnit (hθ : HInvariant θ) : IsUnit (jB θ ⟨θ, hθ⟩) := by
  let ti : FixedPoints.subalgebra k (ringB θ) SL(4, k) :=
    ⟨⟨fun p => (eval p.1.2 θ)⁻¹, thetaInv_mem, fun _ _ h => congrArg (·⁻¹) (theta_rel hθ h)⟩, fun g => rfl⟩
  exact IsUnit.of_mul_eq_one ti (Subtype.ext (Subtype.ext (_root_.funext fun p => mul_inv_cancel₀ p.2.2)))

lemma jB_eq (hθ : HInvariant θ) (P Q : invAlg k) (h : jB θ P = jB θ Q) :
    (⟨θ, hθ⟩ : invAlg k) * P = ⟨θ, hθ⟩ * Q := by
  refine Subtype.ext (MvPolynomial.funext fun s => ?_)
  change eval s (θ * P.1) = eval s (θ * Q.1)
  rw [map_mul, map_mul]
  by_cases hs : eval s θ = 0
  · rw [hs, zero_mul, zero_mul]
  · congr 1
    exact congrFun (congrArg (fun a => a.1.1) h) (ptY s hs)
end SliceInv

end CubicGIT
