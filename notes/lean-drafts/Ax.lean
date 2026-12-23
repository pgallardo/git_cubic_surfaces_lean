import Defs
open MvPolynomial Matrix
open scoped MatrixGroups TensorProduct
namespace CubicGIT
universe u

/-- INPUT 1 (MFK Thm 2.1), hard directions only. -/
axiom hilbert_mumford (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (f : CubicForm k) (hf : f ≠ 0) :
    (¬ Semistable f → ∃ ρ : OnePS k, HasLimit ρ f 0) ∧
    (¬ Stable f → ∃ ρ : OnePS k, (∃ t, ρ.toHom t ≠ 1) ∧ ∃ h, HasLimit ρ f h)

/-- INPUT 2 (MFK Thm 1.10 (c),(d)) for `π : ℙ V^ss → Proj k[V]^G`: every fibre contains a closed
orbit, and the stable locus is saturated. -/
axiom mumford_quotient (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ f : CubicForm k, Semistable f → ∃ q, Polystable q ∧ GITEquiv f q) ∧
    (∀ f h : CubicForm k, Stable f → Semistable h → GITEquiv f h → Stable h)

/-! ### Luna -/
section Luna
variable (k : Type u) [Field k]

/-- The action of `SL₄(k)` on `A` is algebraic. -/
def IsRegularAction (A : Type u) [CommRing A] [Algebra k A] [MulSemiringAction SL(4, k) A] : Prop :=
  ∀ a : A, ∃ F : MvPolynomial (Fin 4 × Fin 4) A, ∀ g : SL(4, k),
    g • a = eval (fun ij => algebraMap k A ((g : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)) F

variable {k}
/-- The orbit of the `k`-point `x` of `Spec A` is Zariski closed. -/
def PointOrbitClosed {A : Type u} [CommRing A] [Algebra k A] [MulSemiringAction SL(4, k) A]
    (x : A →ₐ[k] k) : Prop :=
  ∀ z : A →ₐ[k] k, (∀ a : A, (∀ g : SL(4, k), x (g • a) = 0) → z a = 0) →
    ∃ g : SL(4, k), ∀ a, z a = x (g • a)

/-- The map induced on invariants by an equivariant map. -/
noncomputable def invMap {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [MulSemiringAction SL(4, k) A] [MulSemiringAction SL(4, k) B]
    [SMulCommClass SL(4, k) k A] [SMulCommClass SL(4, k) k B] (φ : A →ₐ[k] B)
    (hφ : ∀ (g : SL(4, k)) (a : A), φ (g • a) = g • φ a) :
    FixedPoints.subalgebra k A SL(4, k) →ₐ[k] FixedPoints.subalgebra k B SL(4, k) :=
  (φ.comp (FixedPoints.subalgebra k A SL(4, k)).val).codRestrict _
    (fun a g => by
      change g • φ a.1 = φ a.1
      rw [← hφ, show g • a.1 = a.1 from a.2 g])

/-- INPUT 3 (Luna's fundamental lemma) for `Γ = SL₄`, in ring form and shrunk to a principal
saturated neighbourhood `θ ≠ 0` of `y`. -/
axiom luna_fundamental_lemma (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [MulSemiringAction SL(4, k) A] [MulSemiringAction SL(4, k) B]
    [SMulCommClass SL(4, k) k A] [SMulCommClass SL(4, k) k B]
    [Algebra.Smooth k A] [Algebra.Smooth k B]
    (_ : IsRegularAction k A) (_ : IsRegularAction k B)
    (φ : A →ₐ[k] B) (hφ : ∀ (g : SL(4, k)) (a : A), φ (g • a) = g • φ a)
    (y : B →ₐ[k] k)
    (_ : letI := φ.toRingHom.toAlgebra; haveI := RingHom.ker_isPrime y.toRingHom
      Algebra.IsEtaleAt A (RingHom.ker y.toRingHom))
    (_ : PointOrbitClosed y) (_ : PointOrbitClosed (y.comp φ))
    (_ : ∀ g g' : SL(4, k), (∀ a : A, y (g • φ a) = y (g' • φ a)) →
      ∀ b : B, y (g • b) = y (g' • b)) :
    ∃ θ : FixedPoints.subalgebra k B SL(4, k), y θ.1 ≠ 0 ∧
      ((algebraMap _ (Localization.Away θ)).comp (invMap φ hφ).toRingHom).Etale ∧
      CategoryTheory.IsPushout
        (CommRingCat.ofHom (FixedPoints.subalgebra k A SL(4, k)).val.toRingHom)
        (CommRingCat.ofHom ((algebraMap _ (Localization.Away θ)).comp (invMap φ hφ).toRingHom))
        (CommRingCat.ofHom ((algebraMap B (Localization.Away
          ((FixedPoints.subalgebra k B SL(4, k)).val.toRingHom θ))).comp φ.toRingHom))
        (CommRingCat.ofHom (Localization.awayMap
          (FixedPoints.subalgebra k B SL(4, k)).val.toRingHom θ))
end Luna

/-- Zariski topology on the classical points of the affine space `V`. -/
@[reducible] noncomputable def zariski (k : Type u) [Field k] : TopologicalSpace (CubicForm k) :=
  TopologicalSpace.induced
    (fun f => MvPolynomial.pointToPoint (k := k) (fun m : Mon3 => f.1.coeff m.1)) inferInstance

/-- Affine cone (minus vertex) over the orbit of `[f]`; its dimension is `dim (SL₄·[f]) + 1`. -/
def orbitCone {k : Type u} [Field k] (f : CubicForm k) : Set (CubicForm k) := {h | SameOrbit f h}

/-- INPUT 4 (Borel Prop. I.1.8), literal form on cones. NOT RECOMMENDED: avoidable. -/
axiom borel_boundary_dim (k : Type u) [Field k] [IsAlgClosed k] (f h : CubicForm k)
    (_ : f ≠ 0) (_ : h ≠ 0) (_ : InOrbitClosure f h) (_ : ¬ SameOrbit f h) :
    letI := zariski k
    topologicalKrullDim (orbitCone h) < topologicalKrullDim (orbitCone f)

/-- INPUT 4', the consequence the article uses (Borel + orbit dimension formula). -/
axiom borel_boundary (k : Type u) [Field k] [IsAlgClosed k]
    (f h : CubicForm k) (_ : f ≠ 0) (_ : h ≠ 0) (_ : InOrbitClosure f h) (_ : ¬ SameOrbit f h) :
    (projStab h).Infinite
end CubicGIT
