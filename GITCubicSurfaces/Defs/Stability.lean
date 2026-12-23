import GITCubicSurfaces.Defs.Forms

/-!
# Stability, one-parameter subgroups, points of the quotient

Blueprint §3.2, items M0.2 and M0.3.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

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
