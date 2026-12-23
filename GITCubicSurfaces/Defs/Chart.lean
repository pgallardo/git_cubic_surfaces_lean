import GITCubicSurfaces.Defs.Slice
import GITCubicSurfaces.Defs.Stability

/-!
# `Mbar` near `o` as an affine chart, and the ring `k[W]^H`

Blueprint M8 (definitions for the statements). For an invariant `I` of degree `d` the affine chart
`D₊(I)` of `Mbar` has coordinate ring `(k[V]^G[1/I])₀`.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- `𝒪(D₊(I)) = (k[V]^G[1/I])₀`, for `I` homogeneous of degree `d`. -/
noncomputable def chartRing (d : ℕ) (I : MvPolynomial Mon3 k) :
    Subalgebra k (Localization.Away I) :=
  Algebra.adjoin k {x | ∃ (n : ℕ) (P : MvPolynomial Mon3 k), P.IsHomogeneous (n * d) ∧
    IsInvariant P ∧ x * algebraMap _ _ I ^ n = algebraMap _ _ P}

/-- Evaluation at a form `f` with `I(f) ≠ 0`. -/
noncomputable def chartEval (d : ℕ) (I : MvPolynomial Mon3 k) (f : CubicForm k)
    (hI : evalAt I f ≠ 0) : chartRing d I →+* k :=
  (IsLocalization.Away.lift (S := Localization.Away I) I
    (g := eval fun m : Mon3 => f.1.coeff m.1) (isUnit_iff_ne_zero.mpr hI)).comp
    (chartRing d I).val.toRingHom

instance (d : ℕ) (I : MvPolynomial Mon3 k) (f : CubicForm k) (hI : evalAt I f ≠ 0) :
    (RingHom.ker (chartEval d I f hI)).IsPrime := RingHom.ker_isPrime _

/-- The local ring of `Mbar` at the point `π([f])`, computed in the chart `D₊(I)`. -/
abbrev LocalRingAt (d : ℕ) (I : MvPolynomial Mon3 k) (f : CubicForm k) (hI : evalAt I f ≠ 0) :=
  Localization.AtPrime (RingHom.ker (chartEval d I f hI))

/-- Étale ring map (wrapper that fixes the ring instances). -/
def IsEtaleHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) : Prop := φ.Etale

variable (k) in
/-- `k[W]^H`. -/
def invAlg : Subalgebra k (MvPolynomial (Fin 3 ⊕ Fin 3) k) where
  carrier := {P | HInvariant P}
  mul_mem' := fun ha hb σ a h s => by rw [map_mul, map_mul, ha σ a h s, hb σ a h s]
  add_mem' := fun ha hb σ a h s => by rw [map_add, map_add, ha σ a h s, hb σ a h s]
  algebraMap_mem' := fun r σ a _ s => by simp

/-- Evaluation of `k[W]^H_θ` at a point with `θ(s) ≠ 0`. -/
noncomputable def invEval (θ : invAlg k) (s : Fin 3 ⊕ Fin 3 → k) (h : eval s θ.1 ≠ 0) :
    Localization.Away θ →+* k :=
  IsLocalization.Away.lift θ (g := (eval s).comp (invAlg k).val.toRingHom)
    (isUnit_iff_ne_zero.mpr h)

/-- The `H`-orbit of `s` is Zariski closed in `W`. -/
def HClosed (s : Fin 3 ⊕ Fin 3 → k) : Prop :=
  ∀ s', (∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
    (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval s' P = 0) →
    ∃ σ a, ∏ i, a i = 1 ∧ s' = sliceAct σ a s

/-- Ideal of the locus of singular surfaces in the chart. -/
noncomputable def singIdeal (d : ℕ) (I : MvPolynomial Mon3 k) : Ideal (chartRing d I) :=
  ⨅ (f : CubicForm k) (h : evalAt I f ≠ 0) (_ : ∃ p, SingularAt f p), RingHom.ker (chartEval d I f h)

/-- `R/J` is regular local of dimension `n`. -/
def RegularQuotient (R : Type*) [CommRing R] (J : Ideal R) (n : ℕ) : Prop :=
  IsRegularLocalRing (R ⧸ J) ∧ ringKrullDim (R ⧸ J) = n

end CubicGIT
