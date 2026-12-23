# Luna's fundamental lemma: the approved statement

Patricio approved this statement on 2026-12-21, 17:36 Pacific. It is in `GITCubicSurfaces/Axioms/Luna.lean`. It is the third and last assumed statement in the plan, next to `hilbert_mumford` and `mumford_quotient`. It is used only for the remaining part of Theorem C (blueprint M8).

## In words

Let k be algebraically closed of characteristic 0, let X and Y be smooth affine varieties with algebraic actions of SL₄, let φ : Y → X be equivariant, and let y be a point of Y. Suppose that

1. φ is étale at y;
2. the orbits of y and of φ(y) are closed;
3. φ is injective on the orbit of y.

Then there is an invariant function θ on Y with θ(y) ≠ 0 such that, on the open set Y_θ where θ ≠ 0,

- the induced map of quotients Y_θ//SL₄ → X//SL₄ is étale, and
- Y_θ is the fibre product of X and Y_θ//SL₄ over X//SL₄.

## Compared with the article

The article's Theorem `luna` allows any reductive group and gives a saturated affine open neighbourhood. The statement here is the case of SL₄, with a neighbourhood of the form θ ≠ 0. It does not say that the image of Y_θ is affine. The audit compared it with Kraft, 4.3.4; Luna's paper and Drézet's survey were not opened.

## In Lean

X = Spec A and Y = Spec B, so φ is a ring map A → B and y is an algebra map B → k.

```lean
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
```

## Use

The statement was used in the proof of Theorem C (M8) without any change.
