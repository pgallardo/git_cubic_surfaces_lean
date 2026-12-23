import Targets
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

/-- transport of the local equation under coordinate changes is definitional up to `subst_mul` -/
lemma localEq_smul (M : Matrix (Fin 4) (Fin 4) k) (g : SL(4, k)) (f : CubicForm k) :
    localEq M (g • f) = localEq (M * (g : Matrix (Fin 4) (Fin 4) k)) f := by
  simp only [localEq, smul_val, subst_mul, AlgHom.comp_apply]

lemma isTypeA_smul_mp (n : ℕ) (g : SL(4, k)) (f : CubicForm k) (p : Fin 4 → k)
    (H : IsTypeA n (g • f) p) : IsTypeA n f (p ᵥ* (g : Matrix (Fin 4) (Fin 4) k)) := by
  obtain ⟨M, hM, rfl, h⟩ := H
  refine ⟨M * (g : Matrix (Fin 4) (Fin 4) k), ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one]; exact hM
  · ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  · rw [← localEq_smul]; exact h

/-- Type `A_n` is transported by linear coordinate changes; no power series needed. -/
lemma isTypeA_smul (n : ℕ) (g : SL(4, k)) (f : CubicForm k) (p : Fin 4 → k) :
    IsTypeA n (g • f) p ↔ IsTypeA n f (p ᵥ* (g : Matrix (Fin 4) (Fin 4) k)) := by
  refine ⟨isTypeA_smul_mp n g f p, fun H => ?_⟩
  have h1 : IsTypeA n (g⁻¹ • (g • f)) (p ᵥ* (g : Matrix (Fin 4) (Fin 4) k)) := by
    rw [inv_smul_smul]; exact H
  have h2 := isTypeA_smul_mp n g⁻¹ (g • f) _ h1
  rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one] at h2
  exact h2

/-- chain rule: singular points move with the coordinates (needed in Theorem A, not listed) -/
lemma eval_subst (g : Matrix (Fin 4) (Fin 4) k) (p : Fin 4 → k) (f : MvPolynomial (Fin 4) k) :
    eval p (subst g f) = eval (p ᵥ* g) f := by
  have : (eval p).comp (subst g).toRingHom = eval (p ᵥ* g) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [subst]
    · intro j
      change eval p (subst g (X j)) = _
      simp [subst_X, Matrix.vecMul, dotProduct, mul_comm]
  exact congrArg (· f) (congrArg DFunLike.coe this)
end CubicGIT
#print axioms CubicGIT.isTypeA_smul
#print axioms CubicGIT.eval_subst
