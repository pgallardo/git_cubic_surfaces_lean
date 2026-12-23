import GITCubicSurfaces.Defs.Singularities

/-!
# The group `H = T ⋊ S₃`, its action on the slice, and the invariants `A, B, E₁, E₂`

Blueprint M7.1 and M7.15 (definitions). The slice `W = k⁶` has coordinates `(u, v)`, indexed by
`Fin 3 ⊕ Fin 3`.
-/

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- `x_j ↦ a_j x_{σ j}` for `j < 3`, `w ↦ w`. -/
def hMat (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => k) (if i = Fin.last 3 then 1 else 0)
    (fun j' => if i = (σ j').castSucc then a j' else 0) j

/-- The action of `hMat σ a` on `W = k⁶`. -/
def sliceAct (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) : Fin 3 ⊕ Fin 3 → k :=
  Sum.elim (fun i => a (σ.symm i) ^ 3 * s (.inl (σ.symm i)))
    (fun i => a (σ.symm i) ^ 2 * s (.inr (σ.symm i)))

/-- Polynomials on `W` invariant under `H = T ⋊ S₃`. -/
def HInvariant (P : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), ∏ i, a i = 1 →
    ∀ s, eval (sliceAct σ a s) P = eval s P

/-- `F_{u,v}` for `s = (u,v)`. -/
noncomputable def sliceAt (s : Fin 3 ⊕ Fin 3 → k) : CubicForm k :=
  sliceForm (fun i => s (.inl i)) (fun i => s (.inr i))

section Inv
variable (k)
/-- `![A, B, E₁, E₂]`; `X i = v_i ^ 3`, `Y i = u_i ^ 2`. -/
noncomputable def invGen : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) k :=
  let U : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) k := fun i => X (.inl i)
  let V : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) k := fun i => X (.inr i)
  ![V 0 * V 1 * V 2, U 0 * U 1 * U 2,
    U 0 ^ 2 * V 1 ^ 3 * V 2 ^ 3 + V 0 ^ 3 * U 1 ^ 2 * V 2 ^ 3 + V 0 ^ 3 * V 1 ^ 3 * U 2 ^ 2,
    V 0 ^ 3 * U 1 ^ 2 * U 2 ^ 2 + U 0 ^ 2 * V 1 ^ 3 * U 2 ^ 2 + U 0 ^ 2 * U 1 ^ 2 * V 2 ^ 3]
end Inv

/-- The torus part of the action. -/
def tact (b : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) : Fin 3 ⊕ Fin 3 → k :=
  Sum.elim (fun i => b i ^ 3 * s (.inl i)) (fun i => b i ^ 2 * s (.inr i))

/-- Permutation of the indices. -/
def pact (σ : Equiv.Perm (Fin 3)) (s : Fin 3 ⊕ Fin 3 → k) : Fin 3 ⊕ Fin 3 → k :=
  s ∘ Sum.map σ.symm σ.symm

lemma sliceAct_eq (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) :
    sliceAct σ a s = tact (a ∘ σ.symm) (pact σ s) := by
  funext x; rcases x with i | i <;> rfl

lemma sliceAct_eq' (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) :
    sliceAct σ a s = pact σ (tact a s) := by
  funext x; rcases x with i | i <;> rfl

lemma prod_comp_symm (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) :
    ∏ i, (a ∘ σ.symm) i = ∏ i, a i := Equiv.prod_comp σ.symm a

lemma tact_eq_sliceAct (b : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) : tact b s = sliceAct 1 b s := by
  funext x; rcases x with i | i <;> rfl

end CubicGIT
