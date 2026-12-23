# Proof research: which route to formalize

Source: `GIT_cubic_surfaces.tex` (850 lines, read in full; "l." = line there). Date: 2026-12-21.
Scope as decided by the user during this work: the four cited inputs (quotient existence, Hilbert–Mumford, Luna's fundamental lemma, Borel's boundary result) may be assumed. Everything else has to be proved.

Status labels: **[L]** compiled in Lean by me against the project's mathlib; **[S]** checked by script; **[P]** proof checked by me on paper only; **[Src]** read in a source I opened; **[U]** unverified (memory, or the article's own citation).

## 0. Summary

**Route.** Follow the article's main chain (maximal families → Lemma `reduce` → singularities), with five changes:

1. **Borel is not needed.** The orbit of `f₀` is closed by a three-line argument from the quotient theorem and Prop. `degenerate`. [L]
2. **Theorem A needs only Hilbert–Mumford.** It does not use the quotient, Luna or Borel.
3. **Replace the splitting lemma.** For `g = XY + h`, solve `g = (X+a)(Y+b) + r(Z)` by one fixed-point iteration. No implicit function theorem, no diagonalization, no Tjurina algebra. [P]
4. **Replace the completeness of P³ in Prop. `sing`** by one 35×35 determinant that is nonzero at the origin. [P]
5. **Replace the geometric Step 2 of Thm. `local`** ((P¹)³ → P³) by the fundamental theorem of symmetric polynomials plus a degree bound. [P]

| Article result | Hilbert–Mumford | Quotient | Luna | Borel |
|---|---|---|---|---|
| Thm. `combinatorial`, Theorem A | yes, (a) and (b) | no | no | no |
| Prop. `degenerate` | yes, through Thm A | no | no | no |
| Thm. `polystable`, Cor. `boundary` (Theorem B) | yes | yes, two clauses | no | **no** (article: yes) |
| Lemmas `stab`, `normal`; Prop. `slicestab`; `k[W]^H` | no | no | no | no |
| Prop. `sing` | no | no | no | no |
| Cor. `slicestable` near 0 (the article's second proof) | yes | no | no | no |
| Thm. `explicitslice`, smoothness of Mbar at `o`, étale part of Cor. `discriminant` | yes | yes | yes | no |

**Axioms to approve.** Two now (`hilbert_mumford`, `mumford_quotient`), one later (`luna_fundamental_lemma`). Do not add a Borel axiom.

**First complete theorem.** Theorem A, on one axiom. Then Theorem B, on two. Then the elementary part of Theorem C, with no new axiom. The Luna part of Theorem C is a separate, much more expensive stage.

**Main risk.** Before Luna: the power-series change of variables (M4). Overall: the scheme/étale bookkeeping around Luna (M8), which may cost more than everything before it.

**Article.** I found no false statement. There are unproved or uncited steps, listed in §3.6.

**Both current axioms look removable later.** Tau Ceti already has the two hard ingredients for Hilbert–Mumford (§2.5).

## 1. Definitions and target statements

### 1.1 Carriers [L]

This file compiles. Decisions it encodes:

- `V` is `homogeneousSubmodule (Fin 4) k 3`. Polynomials on `V` are `MvPolynomial Mon3 k`, where `Mon3` is the type of the 20 exponent vectors, evaluated at the coefficients of `f`.
- `g • f` substitutes `x_j ↦ ∑ᵢ g i j · xᵢ`. This is a left action, and `diag(t^{r})` sends `x_j ↦ t^{r_j} x_j`, as at l.146.
- Points of `P V` are nonzero forms up to `kˣ`. The closure relation uses homogeneous polynomials only.
- API note: in this mathlib the coefficient is `p.coeff m`; the old `MvPolynomial.coeff m p` no longer exists.

```lean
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
```

### 1.2 Fidelity points

| Item | Choice | Bridge lemma to prove |
|---|---|---|
| Closed orbit in `P V^ss` | `ClosedOrbit`, by vanishing of homogeneous polynomials | Equivalent to `IsClosed` for the topology on `ℙ k V` whose closed sets are zero loci of homogeneous polynomials. mathlib has a quotient topology on `ℙ K V` (`Topology/Algebra/Projectivization.lean`), but `V` has no Zariski topology instance; it can be induced along `MvPolynomial.pointToPoint` |
| Stable | semistable + closed orbit in `P V^ss` + finite stabilizer of the point `[f]` in `SL₄`, exactly l.111–118 | None. Agrees with Hoskins, Lemma 5.9 [Src] |
| Point of Mbar | class for `GITEquiv`: the same homogeneous invariants vanish | Equals the point of `Proj k[V]^G`, since a point is a homogeneous prime. Reflexivity, symmetry and transitivity are proved [L] |
| Type `A_n` | `IsTypeA`: some affine chart at `p` with a `k`-algebra isomorphism of `k[[X,Y,Z]]/(local equation)` | Independence of the chart. Optional: comparison with the completed stalk of the scheme |
| "Every singular point" | all `p ≠ 0` with `f(p)=0` and all partials zero | None. For non-reduced or reducible surfaces this is the Jacobian criterion over a perfect field, and it gives the scheme's singular points |

**Shortcuts that would change the theorem.** Each is acceptable only as an intermediate lemma:

- defining stability by the numerical criterion or by the families `N_i`, `U_i`;
- defining `A₁`, `A₂` by rank of the quadratic part and the `z³` coefficient;
- defining Mbar as "stable orbits plus one point";
- restricting "singular points" to isolated ones.

### 1.3 Target statements [L: statements elaborate, proofs are `sorry`]

```lean
import Ax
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

theorem thmA [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    (Stable f ↔ ∀ p, SingularAt f p → IsTypeA 1 f p) ∧
    (Semistable f ↔ ∀ p, SingularAt f p → IsTypeA 1 f p ∨ IsTypeA 2 f p) := sorry

/-- `xyz + w³`. -/
noncomputable def f₀ : CubicForm k :=
  ⟨X 0 * X 1 * X 2 + X 3 ^ 3, by
    refine IsHomogeneous.add ?_ ?_
    · exact ((isHomogeneous_X k 0).mul (isHomogeneous_X k 1)).mul (isHomogeneous_X k 2)
    · simpa using (isHomogeneous_X k (3 : Fin 4)).pow 3⟩

theorem thmB_orbit [IsAlgClosed k] [CharZero k] :
    Polystable (f₀ : CubicForm k) ∧ ¬ Stable (f₀ : CubicForm k) ∧
    ∀ f : CubicForm k, Polystable f → ¬ Stable f → SameOrbit f₀ f := sorry

variable (k) in
/-- `π` is constant exactly on `GITEquiv` classes: points of `Mbar`. -/
def gitSetoid : Setoid {f : CubicForm k // Semistable f} where
  r f h := GITEquiv f.1 h.1
  iseqv := ⟨fun _ _ _ _ _ => Iff.rfl, fun h d P a b => (h d P a b).symm,
    fun h h' d P a b => (h d P a b).trans (h' d P a b)⟩

variable (k) in
def Mbar := Quotient (gitSetoid k)

theorem thmB_boundary [IsAlgClosed k] [CharZero k] (h₀ : Semistable (f₀ : CubicForm k)) :
    {q : Mbar k | ∀ f, Quotient.mk (gitSetoid k) f = q → ¬ Stable f.1} =
      {Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩} ∧
    ∀ f : CubicForm k, ∀ hf : Semistable f,
      (Quotient.mk (gitSetoid k) ⟨f, hf⟩ = Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩ ↔
        ∃ p, SingularAt f p ∧ IsTypeA 2 f p) := sorry

/-- the slice `F_{u,v}` -/
noncomputable def sliceForm (u v : Fin 3 → k) : CubicForm k :=
  ⟨X 0 * X 1 * X 2 + X 3 ^ 3 + ∑ i : Fin 3, (C (u i) * X i.castSucc ^ 3 + C (v i) * (X i.castSucc ^ 2 * X 3)),
    by
      refine ((f₀ (k := k)).2).add (IsHomogeneous.sum _ _ _ fun i _ => ?_)
      refine IsHomogeneous.add ?_ ?_
      · simpa using (isHomogeneous_X k i.castSucc).pow 3 |>.C_mul (u i)
      · simpa using (((isHomogeneous_X k i.castSucc).pow 2).mul (isHomogeneous_X k (3 : Fin 4))).C_mul (v i)⟩

/-- Elementary part of Theorem C (Prop. 5.10 + Cor. 5.9 on `D`), no Luna. -/
theorem thmC_slice [IsAlgClosed k] [CharZero k] :
    ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k, constantCoeff θ ≠ 0 ∧ ∀ u v : Fin 3 → k,
      eval (Sum.elim u v) θ ≠ 0 →
        Semistable (sliceForm u v) ∧ (Stable (sliceForm u v) ↔ ∀ i, (u i, v i) ≠ (0, 0)) := sorry

example [IsAlgClosed k] [CharZero k] : Mbar k = Mbar k := rfl
end CubicGIT
```

`f₀` here is `xyz + w³` (introduction and §5). Section 4 of the article uses `xyw + z³`. Fix one form in Lean and convert once.

### 1.4 Theorem B with and without the actual quotient

- **Without schemes.** `thmB_boundary` above. `Mbar k` is the set of closed points. Cost: a few dozen lines once the orbit theorem is done.
- **With `Proj`.** `AlgebraicGeometry.Proj` exists. One needs a `GradedRing` instance on the invariants, finite generation (for projectivity; Tau Ceti has it for Hopf coactions, §2.5), and the match between closed points and `Mbar k`. Rough cost 400–800 lines.

Do the first now and keep the second as an optional bridge.

## 2. The assumed inputs

### 2.1 How to carry them

| Way | Soundness | Visibility | Installed skills |
|---|---|---|---|
| `axiom` | Sound if and only if the statement is true | Each appears **by name** in `#print axioms` | `lean-workflow`, `lean-orchestrator`, `lean-project-architecture`, `lean-statement-audit` and `lean-learnings` forbid *unauthorized* custom axioms. `lean-statement-audit` provides for an "explicitly approved trust boundary". `lean-tau-ceti` says axioms are only for results Patricio approved assuming |
| `theorem … := by sorry` | Same | All collapse into one `sorryAx`; cannot be told apart from unfinished work | Reserved for `DRAFT_SORRY`: frozen statements that are going to be proved, which other files may not import |
| Hypothesis or structure argument | Same, but the theorem changes shape | Not shown by `#print axioms` at all; visible only in the type | Discouraged explicitly ("do not move proof obligations into hypotheses", no assumption bundles) |

**Recommendation: `axiom`**, one per input, all in one file (for example `GITCubicSurfaces/Axioms.lean`) that imports only the definitions. Record the user's approval of each exact statement beside it. An audit probe should then allow exactly `propext`, `Classical.choice`, `Quot.sound` and the approved names.

### 2.2 The statements [L: this file elaborates]

```lean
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
```

### 2.3 Soundness check of each

**`hilbert_mumford`** (l.159–167, MFK Thm. 2.1).
- Only the hard implications are assumed. The two easy ones are **proved** [L] with standard axioms only: `not_semistable_of_limit_zero` and `not_stable_of_limit`. So the axiom gives back the article's "if and only if", and its right-hand sides match our definition of stability.
- "1-PS" is a group homomorphism `kˣ →* SL(4,k)` whose entries are Laurent polynomials (`tⁿ·entry = p(t)`). Over an infinite field these are the morphisms `G_m → SL₄`.
- The limit exists if and only if `t ↦ ρ(t)f` extends to a polynomial curve, that is, a morphism from `A¹`.
- `f ≠ 0`, `IsAlgClosed` and `CharZero` are as in the article. "Nontrivial" is `∃ t, ρ t ≠ 1`.
- It is stated for abstract 1-PS, so it is no stronger than the cited theorem. The price is that diagonalizability (l.175) must be proved; see M2.
- Sources: Hoskins, Thm. 6.11 with her Lemma 5.9 [Src]. MFK itself was not opened [U]. I also have a complete paper proof of this exact statement (§2.5) [P].
- **Trap.** Do not use the often quoted form "for every `y` in the closure of `G·x` there is a 1-PS with limit `y`" (printed as Hoskins, Thm. 6.13). It is false as printed: if `x` has trivial stabilizer and `y = gx ≠ x`, the limit `y` is fixed by the 1-PS, so the 1-PS is trivial and `y = x`.

**`mumford_quotient`** (l.125–137, MFK Thm. 1.10).
- Only two consequences are assumed: every fibre contains a closed orbit (half of (c)), and the stable locus is saturated (part of (d)).
- Not assumed, because Theorems A and B do not use them: (a), (b), openness of the stable locus, uniqueness of the closed orbit, and "same image if and only if closures meet". Part (a) for `U = {I ≠ 0}` is plain algebra for `Proj` and needs no axiom.
- No quotient object is postulated; `Mbar` is defined from invariants. So the axiom is a pure proposition.
- Sources: Hoskins, Thm. 5.6 (`φ⁻¹(Yˢ) = Xˢ`) and Lemma 5.13 [Src].

**`luna_fundamental_lemma`** (l.487–494).
- Ring form: `X = Spec A`, `Y = Spec B`, `φ : A → B`, group `SL₄` only. Points are `k`-algebra maps to `k`. The action is regular: `g • a` is polynomial in the entries of `g`.
- Hypotheses match l.489–492: both smooth, étale at `y`, both orbits closed, injective on the orbit.
- Conclusion: there is an invariant `θ` with `θ(y) ≠ 0` such that `A^G → (B^G)_θ` is étale and the square with `A → B_θ` is a pushout of rings, i.e. `Y_θ ≅ X ×_{X//G} (Y//G)_θ`.
- It is **weaker** than the published lemma: one group, smooth varieties, principal neighbourhood. Shrinking is legitimate, because a principal open of `Y//G` inside `Y'//G` keeps both properties. The affineness of the image `φ(Y')` is given up; if wanted, it must be recovered.
- Source: Kraft, *Fiber Bundles, Slice Theorem and Applications*, 4.3.4 [Src]: affine `G`-varieties, étale along a closed orbit, closed image orbit, orbit mapped isomorphically. Drézet and Luna were not opened [U].
- Do not add this axiom until M8 starts; its form should be fixed together with its use.

**Borel** (l.450; Prop. I.1.8). Statements that elaborate, for the record:
- `borel_boundary_dim`, the literal statement on affine cones, through `topologicalKrullDim`;
- `borel_boundary`, the consequence actually used: a boundary orbit has infinite stabilizer.

The literal form is not even sufficient by itself: the article also uses `dim(orbit) = dim G − dim(stabilizer)`, which it does not cite. **Not needed**, see §4. Tau Ceti proves the lemma for schemes: `TauCeti.SchemeAction.topologicalKrullDim_orbitBoundary_lt` (`AlgebraicGeometry/GroupAction/LocallyClosed.lean`) and `exists_isClosed_orbit_subset_orbitClosure` (`…/ClosedOrbit.lean`), for a finite-type group scheme acting on a finite-type scheme. Connecting this to our concrete points would mean building `P V^ss` and the action as schemes.

### 2.4 Steps used without proof and not covered by the user's approval

| Used at | Fact | Cheap in our case? |
|---|---|---|
| l.175 | A 1-PS of `SL₄` is diagonalizable, weights sum to 0 | Yes, ~150–200 lines. Write `ρ(t) = ∑ Aₙtⁿ`. Then `AₙAₘ = δₙₘAₙ` and `∑Aₙ = 1`, so `k⁴ = ⊕ im Aₙ`. The determinant gives sum 0; then sort |
| l.121, 326 | `GL₄` and `SL₄` have the same orbits on `P V` | Yes, `IsAlgClosed.exists_pow_nat_eq` |
| l.189, 367 | Rank of the quadratic part is intrinsic | Yes, the jet argument of §3.3 |
| l.218–220 | The Tjurina algebra depends only on the local ring | Not needed after §3.3 |
| l.203 | Formal implicit function theorem | Not needed after §3.3 |
| l.338 | A binary form of positive degree splits; forms in ≥ 2 variables have zeros | Only "a binary form of degree 2 or 3 has a nontrivial zero" and "a quadratic form of rank ≤ 2 is a product of two linear forms". ~100 lines. I found no ready-made mathlib lemma |
| l.404–407 | Irreducible, normal, `dim Mbar = 4` | Not used by A or B; omit from the first scope. The dimension needs fibre-dimension theory |
| l.578 | **MFK Cor. 1.2** for `H = T ⋊ S₃` | Yes, ~150–200 lines, no axiom. Take `p` with `p(0)=1`, `p = 0` on the closed `H`-stable set `Z`. The ideal of `Z` is `T`-stable, so it contains the weight-0 part of `p`, whose constant term is still 1. Average over `S₃`. Only needed for M8 |
| l.632–633 | Orbit dimension and Borel again, for `T` on `W` | Avoid, see §5.2 |
| l.688 | P³ is complete | Avoid, see §5.3 |
| l.482–485, 583, 609–611 | **`Γ ×^H Z`**: exists, affine, smooth, quotient `Z//H`, orbits and stabilizers | **No.** In ring form it is `(k[SL₄] ⊗ k[W₁])^{H̃}`, with `H̃` the preimage of `H` in `SL₄`. Smoothness and the orbit description take real work. M8 only |
| l.591 | Surjective differential between smooth varieties of equal dimension implies étale | Medium. I did not find a directly usable statement. M8 only |
| l.577, 479 | `SL₄`, `PGL₄`, `H` are reductive | Not needed: the axioms are stated for `SL₄` only |
| l.752–757 | Bijective birational onto normal is an isomorphism; projection formula | Avoid, see §5.4 |
| l.767 | Smoothness descends along the étale map `W°//H → Mbar` | Tau Ceti: `Smooth.of_comp_surjective` (`AlgebraicGeometry/Morphisms/Smooth/SourceDescent.lean`; flat and surjective on the source, `f` locally of finite presentation), or `TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom` (`RingTheory/RegularLocalRing/Descent.lean`). Both fit |
| l.803–805 | **Luna's slice theorem** (Ch. III) for stable points | **No.** It does not follow immediately from the fundamental lemma: one also needs `Γ ×^{Γ_f}`, reductivity of `Γ_f`, and an equivariant étale map to the normal space. Leave the final proposition out, or ask the user for a separate approval |

### 2.5 Discharging the axioms later (short note)

Hilbert–Mumford has an elementary proof with no curves and no power series [P]:

1. *Closure.* If all invariants of positive degree vanish at `f`, then `0` lies in the closure of `G·f`. This uses a Reynolds operator. Tau Ceti: `TauCeti.SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra` and `Coalgebra.IsLinearlyReductive.reynolds`, in Hopf/comodule language, so a translation to our concrete action is needed. An alternative is Cayley's Ω-process, done by hand with the apolar pairing.
2. *Valuation ring.* A point of the closure gives a field `K ⊇ k`, a valuation ring `O ⊇ k` and `g ∈ SL₄(K)` with `g·f` reducing to that point. mathlib: `LocalSubring.exists_le_valuationSubring`.
3. *Cartan step.* `g = A·D·B` with `A, B` invertible over `O`, by Smith form over a valuation ring. Tau Ceti: `exists_smith_normal_form_of_preValuationRing` (`LinearAlgebra/Matrix/SmithNormalForm/Basic.lean`). It is stated for square matrices over any `PreValuationRing` and fits directly.
4. *Read off.* The support of the reduction of `B·f` lies in `M_{>0}` (or `M_{≥0}`) of the valuations of `D`. Return from the residue field to `k` by the Nullstellensatz.

Part (b) splits into "orbit not closed" and "infinite stabilizer"; the second uses an unbounded matrix entry. Rough size 1000–1500 lines. Finite generation is also in Tau Ceti (`TauCeti.ComoduleAlgebra.finiteType_coinvariants`). None of this blocks the current plan.

## 3. The concrete part (§§3–4 of the article)

### 3.1 Props. `maxN`, `maxU`: done [L]

Both are **fully proved** in a 48-line scratch file (standard axioms only), following the article's case split. Method: exponents `a b c d : ℕ`, conditions as at l.262, then `interval_cases` and `omega`. "None contains another" is a separate finite check with the article's witnesses (l.291, 311), closed by `decide` [L].

```lean
/-- weights of x^a y^b z^c w^d -/
def wt (r : Fin 4 → ℤ) (a b c d : ℕ) : ℤ := a*r 0 + b*r 1 + c*r 2 + d*r 3
def N1 (a b c d : ℕ) : Prop := d ≤ a
def N2 (a b c d : ℕ) : Prop := 2*d ≤ a+b
def N3 (a b c d : ℕ) : Prop := c+d ≤ 2*a
def U1 (a b c d : ℕ) : Prop := b+c+d < 3*a
def U2 (a b c d : ℕ) : Prop := 5*d < 3*a+b+c
def U3 (a b c d : ℕ) : Prop := c+5*d < 3*a+3*b

theorem maxN (r : Fin 4 → ℤ) (h01 : r 1 ≤ r 0) (h12 : r 2 ≤ r 1) (h23 : r 3 ≤ r 2)
    (hs : r 0 + r 1 + r 2 + r 3 = 0) (hr : r ≠ 0) :
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 ≤ wt r a b c d → N1 a b c d) ∨
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 ≤ wt r a b c d → N2 a b c d) ∨
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 ≤ wt r a b c d → N3 a b c d) := by
  have key : ∀ (Q : ℕ → ℕ → ℕ → ℕ → Prop), (∀ a ≤ 3, ∀ b ≤ 3, ∀ c ≤ 3, ∀ d ≤ 3, a+b+c+d=3 →
      0 ≤ wt r a b c d → Q a b c d) → ∀ a b c d : ℕ, a+b+c+d = 3 → 0 ≤ wt r a b c d → Q a b c d :=
    fun Q h a b c d hd => h a (by omega) b (by omega) c (by omega) d (by omega) hd
  by_cases h1 : 0 < r 1
  · right; left; apply key
    intro a ha b hb c hc d hd; interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp [wt, N2] <;> omega
  by_cases h2 : r 1 = 0 ∧ r 2 = 0
  · left; apply key
    have h0 : 0 < r 0 := by
      by_contra h
      apply hr; funext i; fin_cases i <;> simp <;> omega
    intro a ha b hb c hc d hd; interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp [wt, N1] <;> omega
  · right; right; apply key
    intro a ha b hb c hc d hd; interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp [wt, N3] <;> omega

theorem maxU (r : Fin 4 → ℤ) (h01 : r 1 ≤ r 0) (h12 : r 2 ≤ r 1) (h23 : r 3 ≤ r 2)
    (hs : r 0 + r 1 + r 2 + r 3 = 0) :
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 < wt r a b c d → U1 a b c d) ∨
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 < wt r a b c d → U2 a b c d) ∨
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 < wt r a b c d → U3 a b c d) := by
  have key : ∀ (Q : ℕ → ℕ → ℕ → ℕ → Prop), (∀ a ≤ 3, ∀ b ≤ 3, ∀ c ≤ 3, ∀ d ≤ 3, a+b+c+d=3 →
      0 < wt r a b c d → Q a b c d) → ∀ a b c d : ℕ, a+b+c+d = 3 → 0 < wt r a b c d → Q a b c d :=
    fun Q h a b c d hd => h a (by omega) b (by omega) c (by omega) d (by omega) hd
  by_cases h1 : r 1 ≤ 0
  · left; apply key
    intro a ha b hb c hc d hd; interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp [wt, U1] <;> omega
  by_cases h2 : 0 ≤ r 2
  · right; left; apply key
    intro a ha b hb c hc d hd; interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp [wt, U2] <;> omega
  · right; right; apply key
    intro a ha b hb c hc d hd; interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp [wt, U3] <;> omega
```

### 3.2 Lemma `reduce`, Thm. `combinatorial`

- Use Lemma `reduce`. It leaves two normal forms (`N₁`, `U₃`) instead of six, and both directions of Theorem A use only those. Treating the six families separately would repeat the singularity analysis.
- State each family by its third-column form, not by supports. Prove "support ⊆ set ⇔ normal form" once.
- Rough size: 250–350 lines, mostly explicit substitutions.

### 3.3 The `A_n` characterizations

Let `S = k[[X,Y,Z]]` with maximal ideal `m`.

**Positive direction [P].**

*Lemma F.* Let `h ∈ m²` with quadratic part `sZ²` (`s ∈ k`, possibly 0). Then there are `a, b ∈ m²` and `r ∈ k[[Z]]` with `XY + h = (X+a)(Y+b) + r`, and `r ≡ h(0,0,Z) mod Z⁴`.

*Proof.* Every `p ∈ S` is uniquely `p = X·β(p) + Y·α(p) + p(0,0,Z)` with `α(p) ∈ k[[Y,Z]]`. The maps `α, β` lower order by at most 1. Solve `a = α(h − ab)`, `b = β(h − ab)`, and put `r = (h − ab)(0,0,Z)`. If `(a,b)` changes by `m^j` with `j ≥ 2`, then `ab` changes by `m^{j+2}`, so the right-hand sides change by `m^{j+1}`. The iteration from `(0,0)` stays in `m²` and converges. Finally `Xb + Ya + ab + r = h`, and `ab ∈ m⁴`. ∎ (The algebraic identity is checked [L].)

*Consequences.*
- Rank 3: after a linear change `Q = XY + Z²`, so `r = Z²·unit`, which gives `A₁`.
- `Q = XY` and `e ≠ 0`: `r = eZ³ + …`, which gives `A₂`.
- Replace `Z` by `u^{1/n}Z`. Roots of units exist by `HenselianRing.is_henselian` with the instance `IsAdicComplete.henselianRing`: compiled [L], except that "zero constant term implies membership in `(X,Y,Z)`" was left as `sorry`.

*Lemma G (change of coordinates).* If `x₁,x₂,x₃ ∈ m` have independent linear parts, substitution is an automorphism of `S`.
- Surjective: `surjective_of_mk_map_comp_surjective` (`RingTheory/AdicCompletion/Functoriality.lean`), with the `IsAdicComplete` instance for `MvPowerSeries`.
- Injective: compare lowest-degree parts. Alternatively use that `S` is Noetherian (`MvPowerSeries.isNoetherianRing`).
- The substitution itself is `MvPowerSeries.substAlgHom`. I found no formal inverse function theorem in mathlib or Tau Ceti.

**Negative direction [P].** Let `e : S/(g') ≅ S/(g)`, with `g' = XY + Z^{n+1}`, `g = Q + h`, `h ∈ m³`. Lift the images of `X,Y,Z` to `x₁,x₂,x₃ ∈ m`; their linear parts `ℓᵢ` are independent. Then `x₁x₂ + x₃^{n+1} = u·g` for some `u ∈ S`; put `a = u(0)`.
- *Degree 2.* `Q'(ℓ) = a·Q`, where `Q'` is the quadratic part of `g'`. Since `Q' ≠ 0` and the `ℓᵢ` are independent, `a ≠ 0`. So `rank Q = rank Q'`. This excludes `A₁` when `rank Q ≤ 2`, and `A₂` when `rank Q ≤ 1`.
- *Degree 3, for `n = 2`, `Q = XY`.* `ℓ₁ℓ₂ = aXY`, so up to order `ℓ₁ ∝ X`, `ℓ₂ ∝ Y`. Setting `X = Y = 0` gives `x₁x₂ ∈ Z⁴k[[Z]]`. Comparing `Z³` gives `ℓ₃(0,0,1)³ = a·e`, and the left side is nonzero. So `e ≠ 0`.

**Comparison with the article.** The article's lemma needs the implicit function theorem, square roots of units, diagonalization, and invariance and dimension of the Tjurina algebra. The route above needs one contraction argument and coefficient comparisons in degrees 2 and 3. It proves less (no characterization for all `n`), but Theorem A and Prop. `sing` need only `n = 1, 2`.

*Chart independence.* Two charts at `p` differ by a projective map fixing `p`: a substitution with invertible linear part, and multiplication of the equation by the cube of a unit. So Lemma G gives it. It is needed because `IsTypeA` says "some chart".

### 3.4 Theorem `geometric`

The proof is correct as written. Rank facts: `QuadraticForm.equivalent_weightedSumSquares` and `QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed` (the latter for nondegenerate forms). From a diagonal form one still has to pass by hand to `XY + Z²`, `XY` and `aX²`. Rough size 250–400 lines.

### 3.5 Prop. `degenerate`

Correct. Elementary once Theorem A is available. To conclude `InOrbitClosure f f₀`, use that `t ↦ P(λ(t)f)` is a polynomial; the scratch lemma `evalAt_limit` [L] already does this for constant values, and the vanishing case is the one needed.

### 3.6 Review of the article

Every proof was checked line by line. **No false statement found.** Points to repair or watch:

| Line | Issue |
|---|---|
| 175 | Diagonalizability of 1-PS stated without proof or citation |
| 218–220 | "Depends only on the complete local ring" (Tjurina algebra) is asserted, not proved |
| 408, 451, 629 | Uses `dim orbit = dim G − dim stabilizer`, not cited |
| 450–452 | Borel is avoidable, see §4 |
| 597–600 | "Saturated affine open in `X`, so `π⁻¹(U)` with `U` affine" is used without comment. True: `U` is the spectrum of the invariants |
| 583 | Smoothness and affineness of `Γ ×^H W₁` asserted |
| 632–633 | Second, uncited use of Borel's result |
| 420 vs 502 | `f₀` changes from `xyw+z³` to `xyz+w³` between sections |
| 671 vs 717 | Notation clashes: `A₁, B₁` (linear forms) against type `A₁` and the invariants `A, B`; `ρ` is a 1-PS at l.162 and a power series at l.200; `D` against 𝒟 |
| 803–805 | Uses the full slice theorem, a further cited input beyond the four |

## 4. Theorem B without Borel

**Claim [L].** If every strictly semistable `f` has `f₀` in its orbit closure, then the orbit of `f₀` is closed in `P V^ss`. Compiled as `closedOrbit_of_degenerate`; `#print axioms` lists only `mumford_quotient` and standard axioms.

*Proof.* Let `q` be a polystable point in the fibre of `π([f₀])`. If `q` were stable, `f₀` would be stable by saturation, which is false because `T` is infinite. So `q` is strictly semistable, and Prop. `degenerate` gives `[f₀] ∈ closure(G·q)`. That orbit is closed in `P V^ss`, so `f₀ ∈ G·q`, and the orbit of `f₀` is closed. ∎

**The rest.**
- Uniqueness of the strictly polystable orbit: l.455–456, unchanged.
- Boundary is one point: a strictly semistable `f` satisfies `GITEquiv f f₀`, because invariants are constant along the 1-PS limit. A stable `f` does not, by saturation.
- Fibre description: Theorem A.

**Without the quotient axiom [P].** Possible through semicontinuity of `dim gl₄·h` and explicit linear algebra on the slice, plus closedness of "some singular point has quadratic part of rank ≤ 2". That is several hundred lines more. Not recommended now; it becomes relevant if the axioms are to be removed.

## 5. Theorem C

### 5.1 Formalizable now, no Luna

| Piece | Route | Rough lines |
|---|---|---|
| Lemma `stab` | The article's proof; uses that the singular points of `f₀` are `e₁,e₂,e₃` | 200 |
| Lemma `normal` | Split the 20 monomials into 14 + 6 | 100 |
| Prop. `slicestab` | §5.2 | 150 |
| Prop. `sing`, with `D` | §5.3 | 350 |
| Cor. `slicestable` near 0 | The article's second proof (l.710–712): Prop. `sing` + Theorem A. This is `thmC_slice` in §1.3 | 60 |
| `k[W]^H` | §5.4 | 350 |
| Discriminant identity | `ring`; checked [S] | 20 |

### 5.2 Prop. `slicestab`(a) without dimension theory [P]

Suppose `(u',v')` satisfies every `T`-invariant polynomial relation that holds on `T·(u,v)`.
1. Choose `mᵢ ∈ {uᵢ², vᵢ³}` nonzero at `(u,v)`. The product `m₁m₂m₃` is invariant, so all `mᵢ(u',v') ≠ 0`.
2. Replacing one factor `mᵢ` by the other choice gives the same ratio `uᵢ² : vᵢ³` for both points. So there are `aᵢ` with `u'ᵢ = aᵢ³uᵢ` and `v'ᵢ = aᵢ²vᵢ`, and `ζ = a₁a₂a₃` satisfies `ζ⁶ = 1`.
3. `aᵢ` may be changed by a cube root of 1 if `vᵢ = 0`, and by a sign if `uᵢ = 0`. If no `vᵢ` vanishes, the invariant `v₁v₂v₃` gives `ζ² = 1`. If no `uᵢ` vanishes, `u₁u₂u₃` gives `ζ³ = 1`. In all four cases the allowed changes make `ζ = 1`. ∎

Part (b) is elementary as written.

### 5.3 Prop. `sing` without completeness of P³ [P]

Consider seven forms in `x,y,z,w` with coefficients in `k[u,v]`: the four partials of `F_{u,v}`, and `xᵢ(xᵢ² − AᵢBᵢ)` for `i = 1,2,3` (`Aᵢ, Bᵢ` as at l.671 and its permutations). A common zero is exactly a singular point outside `O₁∪O₂∪O₃`.

At `u = v = 0` they are `yz, xz, xy, 3w², x³, y³, z³`. Every one of the 35 monomials of degree 4 is a multiple of one of these. For each such monomial choose one multiple `ν·Fⱼ` and form the 35×35 coefficient matrix `M(u,v)`. Then `M(0)` is diagonal with entries 1 or 3. Put `θ = det M`, so `θ(0) ≠ 0`.

If `θ(u,v) ≠ 0`, a common zero `p` kills all degree-4 monomials, so `p = 0`. Hence `{θ ≠ 0}` works as `D`. For an `H`-stable `D`, take the union of its `H`-translates. The determinant is never expanded.

The implication on `O₁` (`y = z = 0`) and the discriminant computation compile [L]. The type at the singular point follows from Lemma F after a linear change of `y,z`.

### 5.4 `k[W]^H` algebraically [P]

Step 1 of the article (l.728–742) is elementary: keep it. Replace Step 2:

1. Set `Yᵢ = 1`. Then `R_m` becomes the polynomials in `X₁,X₂,X₃` of degree ≤ m in each variable, `S₃`-equivariantly, and `E₃, E₂, E₁, E₀` become `1, e₁, e₂, e₃`.
2. By `MvPolynomial.esymmAlgEquiv`, a symmetric `p` is `q(e₁,e₂,e₃)` for a unique `q`.
3. *Degree bound:* `deg_{X₁} p = totalDegree q`. Let `N = totalDegree q` with top part `q_N`. The coefficient of `X₁^N` in `p` is `q_N(1, X₂+X₃, X₂X₃)`. It is nonzero because `X₂+X₃` and `X₂X₃` are algebraically independent and `q_N` is homogeneous and nonzero.
4. So `totalDegree q ≤ m`, and homogenizing with `E₃` writes the element of `R_m^{S₃}` uniquely as a form of degree `m` in `E₀,…,E₃`.

Step 3 of the article then gives `k[W]^H = k[A,B,E₁,E₂]`, polynomial. I did not find the degree bound in mathlib. Consistency check [S]: the bigraded Hilbert series agree up to total degree 30.

### 5.5 What needs Luna

Thm. `explicitslice` (a)–(c), "Mbar is smooth at `o`", the preimage and smoothness statement for the discriminant, and the first proof of Cor. `slicestable`. Beyond the axiom one needs:

- `X = π⁻¹({I ≠ 0})` as a smooth affine `SL₄`-variety (degree-0 part of `k[V][1/I]`) with a regular action;
- `Y = SL₄ ×^{H̃} W₁`: ring, smoothness, action, invariants equal to `k[W₁]^H`;
- étaleness at one point from the tangent computation;
- closedness of both orbits, and MFK Cor. 1.2 for `H`;
- descent of smoothness (Tau Ceti, §2.4).

I did not write a Lean statement for `explicitslice`.

## 6. Recommended plan

Line counts are rough guesses from the scratch files, not measurements.

| # | Milestone | Depends on | Axioms | Lines | Risk |
|---|---|---|---|---|---|
| M0 | Definitions, easy halves of Hilbert–Mumford, closure API | – | – | 350 (≈300 exist in scratch) | low |
| M1 | Props. `maxN`, `maxU` | – | – | 60 (exists) | done |
| M2 | 1-PS diagonalization; Cor. `hmsupp`; Thm. `combinatorial` | M0, M1 | HM | 350 | low–medium |
| M3 | Lemma `reduce`; quadratic and binary form facts | M0 | – | 350 | low |
| M4 | Power series: Lemmas F and G, roots of units, negative direction, chart independence | – | – | 600–900 | **medium–high** |
| M5 | **Theorem A** | M2, M3, M4 | HM | 300 | low |
| M6 | Prop. `degenerate`; **Theorem B**, set-level Mbar | M5 | HM, quotient | 300 | low |
| M7 | Elementary part of Theorem C (§5.1) | M4; M5 for `slicestable` only | HM for `slicestable` only | 1200 | medium |
| M8 | Luna: `explicitslice`, smoothness at `o`, discriminant | M6, M7 | HM, quotient, Luna | 2000–4000 | **high** |

M1, M3 and M4 are independent of each other and can run in parallel after M0. In M7, the stabilizer, normal space, `slicestab` and `k[W]^H` need only M0.

**Rejected alternatives.**
- M2: a diagonal-form axiom. It saves ~200 lines, but assumes slightly more than the cited theorem. Keep as fallback.
- M3: six separate families.
- M4: the article's splitting lemma.
- M6: a Borel axiom; or the Tau Ceti closed-orbit theorem, which needs a scheme model of `P V^ss`.
- M7: (P¹)³ → P³; completeness of P³.
- M8: a tailor-made axiom stating the conclusion of `explicitslice`. It would assume much more than the user approved.

**Left out unless requested:** Cor. `dimension`; the final proposition on stable points (needs Luna's slice theorem); the remark on Mbar ≅ P(1,2,3,4,5), which the article itself does not use.

**Needs the user:** approval of the exact statements of `hilbert_mumford` and `mumford_quotient`. Later, the Luna statement, and whether the final proposition is in scope.

## 7. Checks run

Scratch directory: `/private/tmp/claude-501/s/712311112617/scratchpad/research` (temporary).

| Check | Result |
|---|---|
| `Defs.lean`, `Ax.lean`, `Targets.lean` | Elaborate; only `Targets` contains `sorry` (4 target theorems) |
| `Check.lean`: `not_semistable_of_limit_zero`, `not_stable_of_limit` | Proved; axioms `propext`, `Classical.choice`, `Quot.sound` |
| `Check.lean`: `closedOrbit_of_degenerate` | Proved; project axiom `mumford_quotient` only |
| `Comb.lean`: `maxN`, `maxU` | Proved; standard axioms only |
| `Incl.lean`: no family contains another | Proved by `decide` |
| `Poly.lean`: Lemma F identity, O₁ implication, discriminant | Proved |
| `Poly.lean`: roots of units in `k[[X,Y,Z]]` | Compiles with one `sorry` (membership in the ideal of the variables) |
| `Chk2.lean`: `#check` of about 40 mathlib names | All exist except one name I had guessed, `IsAlgClosed.exists_eval_eq_zero_of_isHomogeneous`; not used in this report |
| `chk.py`: 20 monomials; the six table rows | Correct; set sizes 13, 13, 11, 10, 11, 12 |
| `chk.py`: 13 560 normalized λ with entries up to 30 | 17 distinct `M_{≥0}` and 17 distinct `M_{>0}`; the maximal ones are exactly `N₁,N₂,N₃` and `U₁,U₂,U₃` |
| `inv.py`: Hilbert series of `k[W]^H` against `k[A,B,E₁,E₂]` | Equal up to total degree 30 (226 dimensions) |
| `inv.py`: discriminant expansion 64, 432, 2916, 19683 | Correct |
| `inv.py`: `3ε+2δ` distinct mod 6 | Correct |

**Tau Ceti.** All declarations named here were read in the source at tag v4.37.0. None was compiled by me.

**Sources opened.** V. Hoskins, *Moduli problems and geometric invariant theory* (https://userpage.fu-berlin.de/hoskins/M15_Lecture_notes.pdf). H. Kraft, *Fiber Bundles, Slice Theorem and Applications* (https://dmi.unibas.ch/fileadmin/user_upload/dmi/Personen/Kraft_Hanspeter/Fiber_Bundles_Slice_Theorem.pdf), in extracted text with some garbled symbols.

**Not established.** MFK, Borel, Luna and Drézet were not opened, so theorem numbers there are the article's. Everything marked [P] is unformalized. The cost of M8 is a guess.
