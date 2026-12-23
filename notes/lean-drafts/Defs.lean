import Mathlib
open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT
universe u
variable (k : Type u) [Field k]

/-- `V = k[x,y,z,w]_3`. -/
abbrev CubicForm := homogeneousSubmodule (Fin 4) k 3

/-- The 20 cubic monomials (exponent vectors). -/
abbrev Mon3 := {m : Fin 4 →₀ ℕ // m.degree = 3}

variable {k}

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

/-- Value at `f` of a polynomial `P` in the 20 coefficients. -/
noncomputable def evalAt (P : MvPolynomial Mon3 k) (f : CubicForm k) : k :=
  eval (fun m : Mon3 => f.1.coeff m.1) P

def IsInvariant (P : MvPolynomial Mon3 k) : Prop :=
  ∀ (g : SL(4, k)) (f : CubicForm k), evalAt P (g • f) = evalAt P f

def Semistable (f : CubicForm k) : Prop :=
  ∃ (d : ℕ) (P : MvPolynomial Mon3 k), 0 < d ∧ P.IsHomogeneous d ∧ IsInvariant P ∧ evalAt P f ≠ 0

/-- `[h] = g • [f]` in `ℙ V` for some `g ∈ SL₄`. -/
def SameOrbit (f h : CubicForm k) : Prop := ∃ (g : SL(4, k)) (c : kˣ), h = c • (g • f)

/-- `[h]` lies in the Zariski closure of `SL₄ · [f]` in `ℙ V`. -/
def InOrbitClosure (f h : CubicForm k) : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial Mon3 k), P.IsHomogeneous d →
    (∀ g : SL(4, k), evalAt P (g • f) = 0) → evalAt P h = 0

/-- The orbit of `[f]` is closed in `ℙ V^ss`. -/
def ClosedOrbit (f : CubicForm k) : Prop := ∀ h, Semistable h → InOrbitClosure f h → SameOrbit f h

/-- Stabilizer in `SL₄` of the point `[f] ∈ ℙ V`. -/
def projStab (f : CubicForm k) : Set SL(4, k) := {g | ∃ c : kˣ, g • f = c • f}

def Polystable (f : CubicForm k) : Prop := Semistable f ∧ ClosedOrbit f
def Stable (f : CubicForm k) : Prop := Polystable f ∧ (projStab f).Finite

/-- A one-parameter subgroup `𝔾ₘ → SL₄` on `k`-points: a group homomorphism with Laurent
polynomial entries. -/
structure OnePS (k : Type u) [Field k] where
  toHom : kˣ →* SL(4, k)
  regular : ∀ i j, ∃ (n : ℕ) (p : Polynomial k), ∀ t : kˣ,
    (t : k) ^ n * (toHom t : Matrix (Fin 4) (Fin 4) k) i j = p.eval (t : k)

/-- `lim_{t→0} ρ(t)·f = h` in `V`: `t ↦ ρ(t)·f` extends to a polynomial curve with value `h` at 0. -/
def HasLimit (ρ : OnePS k) (f h : CubicForm k) : Prop :=
  ∃ F : Mon3 → Polynomial k,
    (∀ (t : kˣ) (m : Mon3), (ρ.toHom t • f).1.coeff m.1 = (F m).eval (t : k)) ∧
    ∀ m : Mon3, h.1.coeff m.1 = (F m).eval 0

/-- Same image under `π : ℙ V^ss → Proj k[V]^G`. -/
def GITEquiv (f h : CubicForm k) : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial Mon3 k), P.IsHomogeneous d → IsInvariant P →
    (evalAt P f = 0 ↔ evalAt P h = 0)

end CubicGIT
