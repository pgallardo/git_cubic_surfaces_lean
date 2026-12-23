import Mathlib

/-!
# Cubic forms and the action of `SL₄`

Blueprint §3.1, item M0.1. `g • f` substitutes `x_j ↦ ∑ i, g i j * x_i`, which is a left action.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

variable (k) in
/-- `V = k[x,y,z,w]_3`. -/
abbrev CubicForm := homogeneousSubmodule (Fin 4) k 3

/-- The 20 cubic monomials (exponent vectors). -/
abbrev Mon3 := {m : Fin 4 →₀ ℕ // m.degree = 3}


/-- Linear substitution `x_j ↦ ∑ i, g i j * x_i`. -/
noncomputable def subst (g : Matrix (Fin 4) (Fin 4) k) :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k :=
  aeval (gᵀ.toMvPolynomial)

lemma subst_X (g : Matrix (Fin 4) (Fin 4) k) (j : Fin 4) :
    subst g (X j) = ∑ i, C (g i j) * X i := by
  simp [subst, Matrix.toMvPolynomial, C_mul_X_eq_monomial]

lemma subst_mul (g h : Matrix (Fin 4) (Fin 4) k) :
    subst (g * h) = (subst g).comp (subst h) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, subst_X, map_sum, map_mul, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, algHom_C, algebraMap_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

lemma subst_one : subst (1 : Matrix (Fin 4) (Fin 4) k) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [subst_X, Matrix.one_apply]

lemma subst_mem (g : Matrix (Fin 4) (Fin 4) k) {f : MvPolynomial (Fin 4) k} {n : ℕ}
    (hf : f.IsHomogeneous n) : (subst g f).IsHomogeneous n := by
  have := hf.aeval (gᵀ.toMvPolynomial) (n := 1) (fun j => Matrix.toMvPolynomial_isHomogeneous _ _)
  simpa [subst] using this

noncomputable instance : MulAction SL(4, k) (CubicForm k) where
  smul g f := ⟨subst (g : Matrix (Fin 4) (Fin 4) k) f.1, subst_mem _ f.2⟩
  one_smul f := Subtype.ext
    (DFunLike.congr_fun ((congrArg subst (Matrix.SpecialLinearGroup.coe_one)).trans subst_one) f.1)
  mul_smul g h f := Subtype.ext
    (DFunLike.congr_fun ((congrArg subst (Matrix.SpecialLinearGroup.coe_mul g h)).trans (subst_mul _ _)) f.1)

lemma smul_val (g : SL(4, k)) (f : CubicForm k) :
    (g • f).1 = subst (g : Matrix (Fin 4) (Fin 4) k) f.1 := rfl

/-- Evaluation after a coordinate change. -/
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
