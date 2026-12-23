import GITCubicSurfaces.Defs.Stability

/-!
# Singular points, type `A_n`, the form `f₀`, the points of `Mbar`, the slice

Blueprint §3.3 and §3.4.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- Local equation at the point `M 3` in the affine chart given by the rows of `M`. -/
noncomputable def localEq (M : Matrix (Fin 4) (Fin 4) k) (f : CubicForm k) : MvPowerSeries (Fin 3) k :=
  ((aeval ![X 0, X 1, X 2, 1] (subst M f.1) : MvPolynomial (Fin 3) k) : MvPowerSeries (Fin 3) k)

def SingularAt (f : CubicForm k) (p : Fin 4 → k) : Prop :=
  p ≠ 0 ∧ eval p f.1 = 0 ∧ ∀ i, eval p (pderiv i f.1) = 0

/-- Complete local ring at `p` is `k[[X,Y,Z]]/(XY+Z^(n+1))`. -/
def IsTypeA (n : ℕ) (f : CubicForm k) (p : Fin 4 → k) : Prop :=
  ∃ M : Matrix (Fin 4) (Fin 4) k, IsUnit M.det ∧ M 3 = p ∧
    Nonempty ((MvPowerSeries (Fin 3) k ⧸ Ideal.span {localEq M f}) ≃ₐ[k]
      (MvPowerSeries (Fin 3) k ⧸ Ideal.span
        {(MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 2 ^ (n + 1) :
          MvPowerSeries (Fin 3) k)}))

/-- `xyz + w³`. -/
noncomputable def f₀ : CubicForm k :=
  ⟨X 0 * X 1 * X 2 + X 3 ^ 3, by
    refine IsHomogeneous.add ?_ ?_
    · exact ((isHomogeneous_X k 0).mul (isHomogeneous_X k 1)).mul (isHomogeneous_X k 2)
    · simpa using (isHomogeneous_X k (3 : Fin 4)).pow 3⟩

variable (k) in
/-- `π` is constant exactly on `GITEquiv` classes: points of `Mbar`. -/
def gitSetoid : Setoid {f : CubicForm k // Semistable f} where
  r f h := GITEquiv f.1 h.1
  iseqv := ⟨fun _ _ _ _ _ => Iff.rfl, fun h d P a b => (h d P a b).symm,
    fun h h' d P a b => (h d P a b).trans (h' d P a b)⟩

variable (k) in
def Mbar := Quotient (gitSetoid k)

/-- the slice `F_{u,v}` -/
noncomputable def sliceForm (u v : Fin 3 → k) : CubicForm k :=
  ⟨X 0 * X 1 * X 2 + X 3 ^ 3 + ∑ i : Fin 3, (C (u i) * X i.castSucc ^ 3 + C (v i) * (X i.castSucc ^ 2 * X 3)),
    by
      refine ((f₀ (k := k)).2).add (IsHomogeneous.sum _ _ _ fun i _ => ?_)
      refine IsHomogeneous.add ?_ ?_
      · simpa using (isHomogeneous_X k i.castSucc).pow 3 |>.C_mul (u i)
      · simpa using (((isHomogeneous_X k i.castSucc).pow 2).mul (isHomogeneous_X k (3 : Fin 4))).C_mul (v i)⟩

end CubicGIT
