# Blueprint: formalizing *The GIT quotient of cubic surfaces*

Written 2026-12-21 for the agents that will write the Lean library and for Patricio. The article is `GIT_cubic_surfaces.tex`; "l." and "ll." mean line numbers there. Lean and mathlib are v4.37.1. Sources for this outline: `notes/proof-research.md` (the research report), `notes/proof-research-audit.md` (the independent audit, whose corrections take precedence) and `notes/lean-drafts/`.

**Website.** The Lean blueprint with the dependency graph is in the folder `blueprint/` (since 2026-12-22). This file stays as the working plan.

**How to read the Lean.** A block fenced as `lean` is copied verbatim from a draft file, named just above it. A block fenced as `text` and marked **not compiled** is a proposed name and signature that nobody has checked. "Compiled" means that the research or the audit compiled it; "checked on paper" means that nobody has formalized it. Nothing was compiled while writing this document. Line counts are estimates of judgement, not measurements.

**Status labels.** *proved in a draft*: a proof without `sorry` exists in `notes/lean-drafts/`. *proved in `<file>`*: proved in the library `GITCubicSurfaces/`. *statement only*: the Lean statement exists there and elaborates, with a `sorry` proof. *to do*: no Lean statement.

## 1. Summary

**Goal.** Formalize the results of the article in Lean 4, assuming only general theorems of geometric invariant theory that Patricio has allowed: existence of the GIT quotient, the Hilbert–Mumford criterion, Luna's fundamental lemma and Borel's orbit-boundary result.

**Route.** The article's main chain is kept: maximal destabilized families, then Lemma `reduce`, then singularities. The changes to the article's proofs are these.

| Change | Article | Replacement | Reason |
|---|---|---|---|
| Closed orbit of $f_0$ | Borel and orbit dimensions, ll. 448–453 | Saturation and fibres of the quotient, together with Prop. `degenerate` (M6.4) | Borel is then not needed. Compiled. |
| $A_n$ criteria | Splitting lemma, ll. 194–233 | One fixed-point iteration (M4.2) and coefficient comparison in degrees 2 and 3 (M4.7, M4.8) | No implicit function theorem and no Tjurina algebra. Only $n=1,2$ are needed. |
| Singularities on the slice | Completeness of $\mathbb P^3$, ll. 686–690 | One $35\times35$ determinant (M7.8) | Elementary, and gives a principal open set. |
| $S_3$-invariants | Geometry of $(\mathbb P^1)^3\to\mathbb P^3$, ll. 744–759 | Symmetric polynomials and a degree bound (M7.14) | Elementary algebra. |
| Closedness of torus orbits on $W$ | Orbit dimensions, ll. 628–634 | Invariant monomials (M7.5) | No dimension theory. |

**Scope stages.**

| Stage | Content | Milestones | Axioms |
|---|---|---|---|
| Theorem A | $f$ is stable iff all singular points are $A_1$; semistable iff all are $A_1$ or $A_2$ | M0–M5 | `hilbert_mumford` |
| Theorem B | $f_0$ gives the only strictly polystable orbit; the boundary is one point; its fibre | M6 | done, except optional M6.8 |
| Theorem C, elementary part | stabilizer, normal space, stability and singularities on the slice, $k[W]^H$ | M7 | `hilbert_mumford` for the two stability statements only |
| Theorem C, Luna part | étale slice, smoothness of $\overline M$ at $o$, smoothness of the discriminant | M8 | all three |

**Status today (2026-12-21).** M0 to M8 are done, except the optional items M0.8, M6.8 and M8.11. The library builds without `sorry` and contains **Theorem A** (`thmA`), **Theorem B** (`thmB_orbit`, `thmB_boundary`, `thmB_fibre`) and **Theorem C** (the M7 theorems, and `explicitslice`, `thmC_slice_ac`, `thmC_smooth`, `thmC_disc_smooth`, `thmC_disc_preimage`). All three axioms were approved by Patricio on 2026-12-21. §9 lists what the article contains and the library does not.

**Main risks.** The proofs are checked by Lean. What remains to be judged by a reader is whether the statements say what the article says; §8 records which statements an independent audit has seen.

## 2. Assumed inputs

**Decided by Patricio:** the four cited inputs may be assumed, and Tau Ceti may be used where mathlib lacks something (see `.claude/skills/lean-tau-ceti/SKILL.md`; since M8 it is a dependency, §6).

**Recommended, and used below:**

1. The inputs are carried as named `axiom`s, so that each appears by name in `#print axioms`. A `sorry` would merge with unfinished work, and a hypothesis argument would not show in `#print axioms` at all.
2. `hilbert_mumford` and `mumford_quotient` (both clauses) are added now; `luna_fundamental_lemma` when M8 started.
3. No Borel axiom. This drops an input that Patricio allowed, because it is not needed.

The exact Lean statement of each axiom must be approved by Patricio before anything uses it.

### 2.1 `hilbert_mumford`

**Status: approved by Patricio on 2026-12-21; in `GITCubicSurfaces/Axioms.lean`.** Cited theorem: Hilbert–Mumford, ll. 159–167.

Copied from `notes/lean-drafts/Ax.lean`:

```lean
/-- INPUT 1 (MFK Thm 2.1), hard directions only. -/
axiom hilbert_mumford (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (f : CubicForm k) (hf : f ≠ 0) :
    (¬ Semistable f → ∃ ρ : OnePS k, HasLimit ρ f 0) ∧
    (¬ Stable f → ∃ ρ : OnePS k, (∃ t, ρ.toHom t ≠ 1) ∧ ∃ h, HasLimit ρ f h)
```

**Reading.** Let $k$ be algebraically closed of characteristic $0$ and $f\neq0$ a cubic form. If every invariant of positive degree vanishes at $f$, then some one-parameter subgroup $\rho$ of $\mathrm{SL}_4$ has $\lim_{t\to0}\rho(t)f=0$. If $f$ is not stable, then some nontrivial one-parameter subgroup $\rho$ has a limit $\lim_{t\to0}\rho(t)f$.

**Differences from the cited theorem.**
- Only the two hard implications are assumed. The two converses are proved (M0.6), so the article's "if and only if" is recovered.
- A one-parameter subgroup is a group homomorphism $k^\times\to\mathrm{SL}_4(k)$ with Laurent polynomial entries (M0.3). It is not assumed to be diagonalizable; that is proved in M2.1.
- "The limit exists" means that $t\mapsto\rho(t)f$ extends to a polynomial curve.
- **Do not replace it** by the statement "every point $y$ of the closure of $G\cdot x$ is the limit of $x$ under a one-parameter subgroup". That is false (if $x$ has trivial stabilizer and $y=gx\neq x$, then $y$ would be fixed by the subgroup).

**Used by:** every "not stable implies a normal form" and "unstable implies a normal form" step: M2.4 onwards.

### 2.2 `mumford_quotient`

**Status: approved by Patricio on 2026-12-21; in `GITCubicSurfaces/Axioms.lean`.** Cited theorem: Mumford's quotient theorem, ll. 125–137.

Copied from `notes/lean-drafts/Ax.lean`:

```lean
/-- INPUT 2 (MFK Thm 1.10 (c),(d)) for `π : ℙ V^ss → Proj k[V]^G`: every fibre contains a closed
orbit, and the stable locus is saturated. -/
axiom mumford_quotient (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ f : CubicForm k, Semistable f → ∃ q, Polystable q ∧ GITEquiv f q) ∧
    (∀ f h : CubicForm k, Stable f → Semistable h → GITEquiv f h → Stable h)
```

**Reading.** (First clause.) For every semistable $f$ there is a polystable $q$ (semistable with closed orbit) lying over the same point of the quotient as $f$. (Second clause.) If $f$ is stable, $h$ is semistable and $f,h$ lie over the same point, then $h$ is stable.

**Differences from the cited theorem.**
- The article speaks of a map $\pi$ to a projective variety $\overline M$. The axiom never constructs $\overline M$. It identifies two points of $\overline M$ through `GITEquiv`: $f$ and $h$ have the same image if exactly the same homogeneous invariants vanish on them. This is the description of points of $\mathrm{Proj}\,k[V]^G$, which is how Mumford constructs $\overline M$. The audit recommends writing this into the docstring shown to Patricio.
- Only half of part (c) (every fibre contains a closed orbit) and part of (d) (the stable locus is saturated) are assumed. Parts (a) and (b), openness of the stable locus, uniqueness of the closed orbit, the geometric quotient, projectivity and the statement "same image iff orbit closures meet" are **not** assumed.

**Used by:** M6.4–M6.7 and M8.

**Smaller alternative (an option, not the plan).** The existence clause can be avoided: assume only saturation, and prove that a strictly semistable $h$ in the closure of the orbit of $f_0$ lies in that orbit, by a rank computation for $\mathfrak{gl}_4\cdot h$. The reduction is compiled, the rank formula was checked by hand and by computer, and the extra cost is roughly 200–300 lines. Copied from `notes/lean-drafts/Sat.lean`:

```lean
/-- MFK Thm 1.10 (d) only: the stable locus is saturated. -/
axiom mumford_saturation (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (f h : CubicForm k) : Stable f → Semistable h → GITEquiv f h → Stable h
```

### 2.3 `luna_fundamental_lemma`

**Status: approved by Patricio on 2026-12-21, 17:36 Pacific**, and used in M8 exactly in this form. It is in `GITCubicSurfaces/Axioms/Luna.lean`. Cited theorem: ll. 487–494.

Copied from `notes/lean-drafts/Ax.lean` (with the three definitions it needs):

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

**Reading.** Let $X=\mathrm{Spec}\,A$ and $Y=\mathrm{Spec}\,B$ be smooth affine varieties with algebraic actions of $\mathrm{SL}_4$, let $\varphi\colon Y\to X$ be equivariant and $y\in Y$ a point. Suppose that $\varphi$ is étale at $y$, that the orbits of $y$ and of $\varphi(y)$ are closed, and that $\varphi$ is injective on the orbit of $y$. Then there is an invariant $\theta$ with $\theta(y)\neq0$ such that $Y_\theta/\!/G\to X/\!/G$ is étale and $Y_\theta\cong X\times_{X/\!/G}(Y_\theta/\!/G)$.

**Differences from the cited theorem.** It is weaker: one group ($\mathrm{SL}_4$), smooth varieties, a principal open neighbourhood. It does not assert that the image $\varphi(Y')$ is affine; if needed, this is recovered by replacing $\theta$ by $\theta\cdot\varphi(a)$ for a suitable $a\in A^G$. The published source checked is Kraft, 4.3.4; Luna and Drézet were not opened.

**Used by:** M8 only.

### 2.4 Borel

The article uses Borel's result at ll. 448–453 (and again, without citation, at ll. 632–633). `Ax.lean` contains two candidate statements, `borel_boundary_dim` and `borel_boundary`. **The plan adds neither** (decision not yet taken by Patricio). The first use is replaced by M6.4, the second by M7.5.

### 2.5 Which article result depends on which axiom

HM = `hilbert_mumford`, Q = `mumford_quotient`, L = `luna_fundamental_lemma`.

| Article result | Lines | HM | Q | L | Blueprint |
|---|---|---|---|---|---|
| Cor. `hmsupp` | ll. 169–183 | yes | | | M2.4 |
| Splitting lemma, Cor. `A2` | ll. 194–233 | | | | replaced by M4 |
| Props. `maxN`, `maxU` | ll. 273–313 | | | | M1 |
| Thm. `combinatorial` | ll. 318–329 | yes | | | M2.5 |
| Lemma `reduce` | ll. 333–356 | | | | M3 |
| Thm. `geometric` (Theorem A) | ll. 369–398 | yes | | | M5 |
| Cor. `dimension` | ll. 400–408 | | | | not planned |
| Prop. `degenerate` | ll. 424–442 | yes | | | M6.1 |
| Thm. `polystable`, Cor. `boundary` (Theorem B) | ll. 444–468 | yes | yes | | M6 |
| Lemmas `stab`, `normal` | ll. 508–548 | | | | M7.3, M7.4 |
| Thm. `explicitslice` | ll. 558–613 | yes | yes | yes | M8 |
| Prop. `slicestab` | ll. 617–639 | | | | M7.5–M7.7 |
| Cor. `slicestable` | ll. 641–649 | yes | | (first proof only) | M7.11 |
| Prop. `sing` | ll. 658–708 | | | | M7.8–M7.10 |
| Thm. `local`, $k[W]^H$ | ll. 717–768 | | | | M7.13–M7.15 |
| Thm. `local`, smoothness at $o$ | ll. 721–723 | yes | yes | yes | M8.9 |
| Cor. `discriminant`, identity | ll. 785–788 | | | | M7.16 |
| Cor. `discriminant`, geometry | ll. 770–791 | yes | yes | yes | M8.10 |
| Stable points | ll. 795–806 | | | full slice theorem | out of scope (decided by Patricio, 2026-12-21) |

## 3. Definitions and conventions

All definitions live in the namespace `CubicGIT`, over `{k : Type u} [Field k]`.

### 3.1 Carriers and action (l. 64, ll. 108–109, ll. 145–147)

Copied from `notes/lean-drafts/Defs.lean`:

```lean
/-- `V = k[x,y,z,w]_3`. -/
abbrev CubicForm := homogeneousSubmodule (Fin 4) k 3

/-- The 20 cubic monomials (exponent vectors). -/
abbrev Mon3 := {m : Fin 4 →₀ ℕ // m.degree = 3}
```

```lean
/-- Linear substitution `x_j ↦ ∑ i, g i j * x_i`. -/
noncomputable def subst (g : Matrix (Fin 4) (Fin 4) k) :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k :=
  aeval (gᵀ.toMvPolynomial)
```

The file proves `subst_X`, `subst_mul`, `subst_one`, `subst_mem`, `smul_val` and the `MulAction SL(4, k) (CubicForm k)` instance.

### 3.2 Invariants, stability, one-parameter subgroups, points of the quotient (ll. 111–118, ll. 143–157)

Copied from `notes/lean-drafts/Defs.lean`:

```lean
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
```

### 3.3 Singularities (ll. 186–189)

Copied from `notes/lean-drafts/Targets.lean`:

```lean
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
```

`IsTypeA n f p` says that in *some* affine chart at $p$ the quotient of $k[[X,Y,Z]]$ by the local equation is isomorphic as a $k$-algebra to $k[[X,Y,Z]]/(XY+Z^{n+1})$. Comparing this with the completed stalk of the scheme is optional and not planned. "Singular point" means the Jacobian criterion at any $p\neq0$; this also covers reducible and non-reduced surfaces.

### 3.4 The boundary point, `Mbar`, the slice

Copied from `notes/lean-drafts/Targets.lean`:

```lean
/-- `xyz + w³`. -/
noncomputable def f₀ : CubicForm k :=
  ⟨X 0 * X 1 * X 2 + X 3 ^ 3, by
    refine IsHomogeneous.add ?_ ?_
    · exact ((isHomogeneous_X k 0).mul (isHomogeneous_X k 1)).mul (isHomogeneous_X k 2)
    · simpa using (isHomogeneous_X k (3 : Fin 4)).pow 3⟩
```

```lean
variable (k) in
/-- `π` is constant exactly on `GITEquiv` classes: points of `Mbar`. -/
def gitSetoid : Setoid {f : CubicForm k // Semistable f} where
  r f h := GITEquiv f.1 h.1
  iseqv := ⟨fun _ _ _ _ _ => Iff.rfl, fun h d P a b => (h d P a b).symm,
    fun h h' d P a b => (h d P a b).trans (h' d P a b)⟩

variable (k) in
def Mbar := Quotient (gitSetoid k)
```

```lean
/-- the slice `F_{u,v}` -/
noncomputable def sliceForm (u v : Fin 3 → k) : CubicForm k :=
  ⟨X 0 * X 1 * X 2 + X 3 ^ 3 + ∑ i : Fin 3, (C (u i) * X i.castSucc ^ 3 + C (v i) * (X i.castSucc ^ 2 * X 3)),
    by
      refine ((f₀ (k := k)).2).add (IsHomogeneous.sum _ _ _ fun i _ => ?_)
      refine IsHomogeneous.add ?_ ?_
      · simpa using (isHomogeneous_X k i.castSucc).pow 3 |>.C_mul (u i)
      · simpa using (((isHomogeneous_X k i.castSucc).pow 2).mul (isHomogeneous_X k (3 : Fin 4))).C_mul (v i)⟩
```

The definitions `hMat`, `sliceAct`, `HInvariant`, `invGen`, `chartRing`, `chartEval`, `LocalRingAt`, `singIdeal`, `RegularQuotient` are given at the milestones that use them.

### 3.5 Conventions that can go wrong

- **Left action.** `g • f` substitutes $x_j\mapsto\sum_i g_{ij}x_i$: column $j$ of $g$ is the image of $x_j$. This is a left action, and $\mathrm{diag}(t^{r_0},\dots,t^{r_3})$ sends $x_j\mapsto t^{r_j}x_j$, as at l. 146. The article's formula $f(t^{r_0}x,\dots)$ read as $f\circ g$ would suggest a right action.
- **Points move by rows.** `eval p (subst g f) = eval (p ᵥ* g) f`. So the chart matrix $M$ sends $[0:0:0:1]$ to its bottom row `M 3`.
- **Two forms of $f_0$.** The article's section on the GIT boundary uses $xyw+z^3$ (l. 420); its section on Luna's theorem and its introduction use $xyz+w^3$ (l. 502). (In the compiled article these are §5 and §6, although the research report says §4 and §5.) Lean has only `f₀` $=xyz+w^3$. M6.1 is arranged so that no conversion theorem is needed.
- **Coefficients.** In this mathlib the coefficient is `p.coeff m`; the old `MvPolynomial.coeff m p` no longer exists.
- **$\mathrm{GL}_4$, $\mathrm{SL}_4$, $\mathrm{PGL}_4$.** Stability is defined with $\mathrm{SL}_4$. Charts and several targets use invertible $4\times4$ matrices; M2.3 is the bridge.
- **Representatives.** `SingularAt f p` holds for every nonzero multiple of $p$. Theorems quantify over all of them.

**Shortcuts that would change a theorem** (allowed only as intermediate lemmas): defining stability by the numerical criterion or by the families; defining $A_1$, $A_2$ by ranks and coefficients; defining $\overline M$ as "stable orbits plus one point"; restricting to isolated singular points.

## 4. Proof outline

Notation: $\mathfrak m$ is the maximal ideal of $S=k[[X,Y,Z]]$. "Up to coordinates" means after replacing $f$ by $c\cdot(g\cdot f)$ with $g$ invertible and $c\neq0$.

### M0. Definitions and basic API

Size about 350 lines, of which about 300 exist. Risk low. No axioms.

**M0.1 Carriers and action.** Definitions of §3.1. l. 64, ll. 108–109. Deps: none. *Proved in a draft* (`Defs.lean`).

**M0.2 Stability notions.** Definitions of §3.2 and §3.3. ll. 111–118, ll. 186–189. Deps: M0.1. *Drafted; statements to be frozen after audit.*

**M0.3 One-parameter subgroups, limits, `GITEquiv`.** §3.2. Deps: M0.1. *Drafted.* `gitSetoid` and `Mbar` are reflexive, symmetric and transitive by construction.

**M0.4 Orbit API.** `SameOrbit` is symmetric and transitive; the closure of an orbit and its closedness depend only on the orbit. Deps: M0.2. *Proved in a draft* (`Check.lean`). Copied from `notes/lean-drafts/Check.lean`:

```lean
lemma evalAt_smul {d : ℕ} {P : MvPolynomial Mon3 k} (hP : P.IsHomogeneous d) (c : k)
    (f : CubicForm k) : evalAt P (c • f) = c ^ d * evalAt P f := by
```

```lean
lemma SameOrbit.symm {f h : CubicForm k} (H : SameOrbit f h) : SameOrbit h f := by
```

```lean
lemma SameOrbit.trans {f h q : CubicForm k} (H : SameOrbit f h) (H' : SameOrbit h q) :
    SameOrbit f q := by
```

```lean
lemma InOrbitClosure.of_sameOrbit {f f' h : CubicForm k} (H : SameOrbit f f')
    (hc : InOrbitClosure f h) : InOrbitClosure f' h := by
```

```lean
lemma ClosedOrbit.of_sameOrbit {f f' : CubicForm k} (H : SameOrbit f f') (hc : ClosedOrbit f) :
    ClosedOrbit f' := fun h hs hcl => H.symm.trans (hc h hs (hcl.of_sameOrbit H.symm))
```

Proofs: $g'\cdot(c\,g\cdot f)=c\,(g'g)\cdot f$, and a homogeneous $P$ of degree $d$ scales by $c^d$.

**M0.5 Invariance of the stability notions.** If `SameOrbit f h`, then `Semistable f ↔ Semistable h`, `Stable f ↔ Stable h`, and `GITEquiv f q ↔ GITEquiv h q`. Deps: M0.4. Proof: invariants satisfy $P(c\,g\cdot f)=c^{d}P(f)$; closed orbits are M0.4; `projStab (c • g • f)` is the conjugate $g\,\mathrm{projStab}(f)\,g^{-1}$, so finiteness is preserved. Size about 50. *Proved in `Orbit.lean`.*

```text
-- not compiled
lemma Semistable.of_sameOrbit (H : SameOrbit f h) (hf : Semistable f) : Semistable h
lemma Stable.of_sameOrbit     (H : SameOrbit f h) (hf : Stable f) : Stable h
lemma GITEquiv.of_sameOrbit   (H : SameOrbit f h) : GITEquiv f h
```

**M0.6 The easy directions of Hilbert–Mumford.** If $\rho(t)f\to0$ then $f$ is unstable; if a nontrivial $\rho$ has a limit then $f$ is not stable. l. 162–166. Deps: M0.3, M0.4. *Proved in a draft* (`Check.lean`, standard axioms only). Copied from `notes/lean-drafts/Check.lean`:

```lean
theorem not_semistable_of_limit_zero [Infinite k] {f : CubicForm k} {ρ : OnePS k}
    (H : HasLimit ρ f 0) : ¬ Semistable f := by
```

```lean
lemma evalAt_limit [Infinite k] {f h : CubicForm k} {ρ : OnePS k} (H : HasLimit ρ f h)
    (P : MvPolynomial Mon3 k) (c : k) (hc : ∀ t, evalAt P (ρ.toHom t • f) = c) :
    evalAt P h = c := by
```

```lean
lemma limit_fixed [Infinite k] {f h : CubicForm k} {ρ : OnePS k} (H : HasLimit ρ f h) (s : kˣ) :
    ρ.toHom s • h = h := by
```

```lean
lemma infinite_range [Infinite k] (ρ : OnePS k) (hρ : ∃ t, ρ.toHom t ≠ 1) :
    (Set.range ρ.toHom).Infinite := by
```

```lean
theorem not_stable_of_limit [Infinite k] {f h : CubicForm k} {ρ : OnePS k}
    (hρ : ∃ t, ρ.toHom t ≠ 1) (H : HasLimit ρ f h) : ¬ Stable f := by
```

Proof idea, for reference: $t\mapsto P(\rho(t)f)$ is a polynomial that is constant on $k^\times$, hence equals its value at the limit; the limit is fixed by $\rho$, so if it were in the orbit of $f$, then $f$ would have an infinite stabilizer.

**M0.7 Orbit closures and `GITEquiv`.** If $h$ is semistable and lies in the closure of the orbit of $f$, then $f$ and $h$ have the same image in $\overline M$. Deps: M0.2, M0.3. *Proved in a draft* (`Sat.lean`; the lemma uses no project axiom). Copied from `notes/lean-drafts/Sat.lean`:

```lean
theorem GITEquiv.of_inOrbitClosure {f h : CubicForm k} (hh : Semistable h)
    (hc : InOrbitClosure f h) : GITEquiv f h := by
```

Proof: one direction is immediate. For the other, take an invariant $Q$ of degree $e>0$ with $Q(h)\neq0$; for an invariant $P$ of degree $d$ the form $Q(f)^dP^e-P(f)^eQ^d$ vanishes on the orbit of $f$, hence at $h$.

**M0.8 Fidelity of `ClosedOrbit` (optional).** `ClosedOrbit f` is equivalent to closedness of the orbit in the topology on semistable points of $\mathbb P V$ whose closed sets are zero loci of homogeneous polynomials. mathlib has a quotient topology on `ℙ K V` but no Zariski topology on $V$; it can be induced along `MvPolynomial.pointToPoint`. Deps: M0.2. Size about 80. Risk low. *To do.*

### M1. Maximal families (ll. 235–313)

Size 60 lines (exists) plus the bridge. Risk low. No axioms.

**M1.1 Proposition `maxN`.** For normalized $\lambda\neq0$, $M_{\ge0}(\lambda)$ lies in $N_1$, $N_2$ or $N_3$. ll. 273–293. Deps: none. *Proved in a draft* (`Comb.lean`). Copied from `notes/lean-drafts/Comb.lean`:

```lean
/-- weights of x^a y^b z^c w^d -/
def wt (r : Fin 4 → ℤ) (a b c d : ℕ) : ℤ := a*r 0 + b*r 1 + c*r 2 + d*r 3
def N1 (a b c d : ℕ) : Prop := d ≤ a
def N2 (a b c d : ℕ) : Prop := 2*d ≤ a+b
def N3 (a b c d : ℕ) : Prop := c+d ≤ 2*a
def U1 (a b c d : ℕ) : Prop := b+c+d < 3*a
def U2 (a b c d : ℕ) : Prop := 5*d < 3*a+b+c
def U3 (a b c d : ℕ) : Prop := c+5*d < 3*a+3*b
```

```lean
theorem maxN (r : Fin 4 → ℤ) (h01 : r 1 ≤ r 0) (h12 : r 2 ≤ r 1) (h23 : r 3 ≤ r 2)
    (hs : r 0 + r 1 + r 2 + r 3 = 0) (hr : r ≠ 0) :
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 ≤ wt r a b c d → N1 a b c d) ∨
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 ≤ wt r a b c d → N2 a b c d) ∨
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 ≤ wt r a b c d → N3 a b c d) := by
```

Proof: the article's three cases ($r_1>0$; $r_1=r_2=0$; otherwise), then `interval_cases` on the exponents and `omega`.

**M1.2 Proposition `maxU`.** The same for $M_{>0}(\lambda)$ and $U_1,U_2,U_3$. ll. 295–313. *Proved in a draft.* Copied from `notes/lean-drafts/Comb.lean`:

```lean
theorem maxU (r : Fin 4 → ℤ) (h01 : r 1 ≤ r 0) (h12 : r 2 ≤ r 1) (h23 : r 3 ≤ r 2)
    (hs : r 0 + r 1 + r 2 + r 3 = 0) :
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 < wt r a b c d → U1 a b c d) ∨
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 < wt r a b c d → U2 a b c d) ∨
    (∀ a b c d : ℕ, a+b+c+d = 3 → 0 < wt r a b c d → U3 a b c d) := by
```

**M1.3 No family contains another.** ll. 291–292, ll. 311–312. *Proved in a draft* (`Incl.lean`, by `decide` on the article's witnesses). Not needed for the theorems.

**M1.4 Bridge to cubic forms.** For each family, "every monomial in the support of $f$ satisfies the condition" is equivalent to the normal form of the third column of the table (ll. 242–258). Only $N_1$ and $U_3$ are needed in both directions:

- $N_1$: $f=wx\,\ell(x,y,z)+c(x,y,z)$;
- $U_3$: $f=w\,q(x,y)+c(x,y,z)$ with no $z^3$ term in $c$.

For $N_2,N_3,U_1,U_2$ one direction suffices: support in the family implies $f=w\,q(x,y)+c$, $f=x\,q(x,y,z,w)+a y^3$, $f=x\,q(x,y,z,w)$, $f=a\,wx^2+c$. Deps: M0.1. Proof: split a cubic by its degree in $w$ and compare exponents as at ll. 260–268. Size about 120. *Proved in `Singular/Cone.lean`.*

```text
-- not compiled; a, b, c, d are the exponents of m : Mon3
def InN1 (f : CubicForm k) : Prop := ∀ m : Mon3, f.1.coeff m.1 ≠ 0 → N1 (m.1 0) (m.1 1) (m.1 2) (m.1 3)
def InU3 (f : CubicForm k) : Prop := ∀ m : Mon3, f.1.coeff m.1 ≠ 0 → U3 (m.1 0) (m.1 1) (m.1 2) (m.1 3)
lemma inN1_iff (f) : InN1 f ↔ ∃ ℓ c, ℓ.IsHomogeneous 1 ∧ c.IsHomogeneous 3 ∧ (vars in x,y,z) ∧ f.1 = X 3 * X 0 * ℓ + c
lemma inU3_iff (f) : InU3 f ↔ ∃ q c, ... ∧ c.coeff (z^3) = 0 ∧ f.1 = X 3 * q + c
```

### M2. One-parameter subgroups and Theorem `combinatorial`

Size about 450 lines. Risk low to medium.

**M2.1 Diagonalization of a one-parameter subgroup.** For every `ρ : OnePS k` there are $g\in\mathrm{SL}_4$ and integers $r_0\ge r_1\ge r_2\ge r_3$ with $\sum r_i=0$ and $\rho(t)=g^{-1}\,\mathrm{diag}(t^{r_0},\dots,t^{r_3})\,g$ for all $t$; if $\rho$ is nontrivial then $r\neq0$. l. 175 (asserted there without proof). Deps: M0.3.

*Proof.* The entries are Laurent polynomials, so $\rho(t)=\sum_n t^nA_n$ with finitely many nonzero matrices $A_n$. From $\rho(st)=\rho(s)\rho(t)$ for all $s,t$ in the infinite group $k^\times$, comparison of coefficients gives $A_nA_m=\delta_{nm}A_n$, and $\rho(1)=1$ gives $\sum A_n=1$. These are orthogonal idempotents, so $k^4=\bigoplus_n\mathrm{im}\,A_n$, with $\rho(t)$ acting by $t^n$ on the $n$-th summand. Let $P$ have as columns a basis adapted to this decomposition, ordered by decreasing $n$; then $\rho(t)=P\,\mathrm{diag}(t^{r})P^{-1}$. Since $\det\rho(t)=1=t^{\sum r_i}$ for all $t$, $\sum r_i=0$. Rescaling one column of $P$ does not change $P\,\mathrm{diag}\,P^{-1}$, so take $\det P=1$ and $g=P^{-1}$. ∎

Size 150–200. *Proved in `OnePS/Diagonal.lean`.*

```text
-- not compiled
def diagPS (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0) : OnePS k
lemma OnePS.exists_diagonal (ρ : OnePS k) :
  ∃ (g : SL(4, k)) (r : Fin 4 → ℤ) (hr : ∑ i, r i = 0), Antitone r ∧
    ∀ t, ρ.toHom t = g⁻¹ * (diagPS r hr).toHom t * g
```

**M2.2 Limits for diagonal subgroups.** `HasLimit (diagPS r) f h` holds iff every $m$ in $\mathrm{supp}\,f$ has $\langle m,r\rangle\ge0$ and $h$ is the weight-zero part of $f$. In particular the limit is $0$ iff all weights in the support are positive. ll. 179–182. Deps: M0.3. Proof: the coefficient of $m$ in $\rho(t)f$ is $c_mt^{\langle m,r\rangle}$; a Laurent monomial $c\,t^{w}$ with $c\neq0$ and $w<0$ agrees with no polynomial on $k^\times$. Also record that `HasLimit ρ f h` implies `HasLimit (g ρ g⁻¹) (g • f) (g • h)` (the action of $g$ on the $20$ coefficients is linear). Size about 80. *Proved in `OnePS/Limits.lean`.*

**M2.3 From $\mathrm{GL}_4$ to $\mathrm{SL}_4$.** If $g$ is an invertible $4\times4$ matrix, $c\neq0$ and `h.1 = C c * subst g f.1`, then `SameOrbit f h`. ll. 121–123, l. 325. Deps: M0.1. Proof: choose $a$ with $a^4=\det g^{-1}$ (`IsAlgClosed.exists_pow_nat_eq`); then $ag\in\mathrm{SL}_4$ and `subst (a • g) f = a^3 • subst g f`. Size about 40. *Proved in `OnePS/Limits.lean`.*

**M2.4 Corollary `hmsupp`.** For $f\neq0$: $f$ is not stable iff there are $g\in\mathrm{SL}_4$ and a normalized $\lambda$ with $\mathrm{supp}(g\cdot f)\subseteq M_{\ge0}(\lambda)$; unstable iff the same with $M_{>0}(\lambda)$. ll. 169–183. Deps: M0.6, M2.1, M2.2. Proof: "only if" is `hilbert_mumford`, then M2.1 and M2.2. "If" is M2.2 (with $g^{-1}\lambda g$) and M0.6. Uses HM. Size about 80. *Proved in `Combinatorial.lean`.*

```text
-- not compiled
theorem not_stable_iff_supp [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
  ¬ Stable f ↔ ∃ (g : SL(4, k)) (r : Fin 4 → ℤ), Antitone r ∧ ∑ i, r i = 0 ∧ r ≠ 0 ∧
    ∀ m : Mon3, (g • f).1.coeff m.1 ≠ 0 → 0 ≤ ∑ i, (m.1 i : ℤ) * r i
theorem not_semistable_iff_supp  -- the same with 0 < ...
```

**M2.5 Theorem `combinatorial`.** $f$ is stable iff, up to coordinates, it lies in none of $N_1,N_2,N_3$; semistable iff it lies in none of $U_1,U_2,U_3$. ll. 318–329. Deps: M1.1, M1.2, M1.4, M2.3, M2.4. Proof: "not stable $\Rightarrow$ some $g\cdot f$ in some $N_i$" is M2.4 with M1.1. The converse uses that $N_i=M_{\ge0}(\lambda_i)$ for the $\lambda_i$ of the table, M2.3 and M2.4. The same for $U_i$. Only the converse for $N_1$ and $U_3$ is needed later (weights $(1,0,0,-1)$ and $(3,3,-1,-5)$). Uses HM in one direction. Size about 80. *Proved in `Combinatorial.lean`.*

### M3. Lemma `reduce`, quadratic forms, transport

Size about 350 lines plus about 100 for transport. Risk low. No axioms. Depends on M0 and M1.4 only.

**M3.1 Zeros of binary forms.** A binary form of degree $2$ or $3$ over an algebraically closed field has a nontrivial zero, and any nonzero vector of a coordinate plane extends to a basis of that plane. l. 338. Deps: none. Proof: if the coefficient of the top power of one variable vanishes, a coordinate vector is a zero; otherwise dehomogenize and take a root. A zero of $q(0,0,z,w)$ also serves for the ternary form $q(0,y,z,w)$, so no separate ternary statement is needed. The research found no ready-made mathlib lemma. Size about 60. *Proved in `Families/Support.lean`.*

**M3.2 Quadratic forms of small rank.** Let $Q$ be a quadratic form in three variables over $k$ (algebraically closed, characteristic $0$). There is an invertible linear change $L$ with $Q\circ L$ equal to exactly one of $XY+Z^2$ (rank 3), $XY$ (rank 2), $X^2$ (rank 1), $0$. In particular rank $\le2$ means that $Q$ is a product of two linear forms. ll. 382–383, ll. 395–397. Deps: none. Proof: diagonalize (`QuadraticForm.equivalent_weightedSumSquares`; `QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed` for nondegenerate forms), rescale by square roots, and use $U^2+V^2=(U+iV)(U-iV)$. The same for a binary form $q(x,y)$. Size about 100. *Proved in `Singular/Quadratic.lean`.*

**M3.3 Lemma `reduce` for $N_2,N_3$.** Up to coordinates every form in $N_2$ or $N_3$ lies in $N_1$. ll. 333–346. Deps: M1.4, M3.1.

*Proof.* $N_2$: $f=w\,q(x,y)+c(x,y,z)$. If $q=0$ there is nothing to do. Otherwise $q$ is a product of linear forms, and after a change of $x,y$ one factor is $x$, so $f=wx\,\ell(x,y)+c'$. $N_3$: $f=x\,q(x,y,z,w)+ay^3$. Take a nontrivial zero of $q(0,0,z,w)$ and change $z,w$ so that it is $(0,1)$. Then $q$ has no $w^2$ term, $q=w\,\ell(x,y,z)+q'(x,y,z)$, and $f=wx\,\ell+(xq'+ay^3)$. ∎

Size about 100. *Proved in `Families/Reduce.lean`.*

**M3.4 Lemma `reduce` for $U_1,U_2$.** Up to coordinates every form in $U_1$ or $U_2$ lies in $U_3$. ll. 348–356. Deps: M1.4, M3.1.

*Proof.* $U_1$: $f=x\,q(x,y,z,w)$. Take a nontrivial zero of $q(0,y,z,w)$ and change $y,z,w$ so that it is $(0,0,1)$. Then $q=w\,\ell(x,y,z)+q'(x,y,z)$. Write $\ell=\alpha x+\ell'(y,z)$ and change $y,z$ so that $\ell'$ is a multiple of $y$. Now $f=w\,x\,\ell(x,y)+x\,q'$, and $xq'$ has no $z^3$ term. $U_2$: $f=a\,wx^2+c(x,y,z)$. Change $y,z$ so that a zero of $c(0,y,z)$ is $(0,1)$; then $c$ has no $z^3$ term. ∎

Size about 100. *Proved in `Families/Reduce.lean`.*

**M3.5 Normal forms of stability.** For $f\neq0$: $f$ is not stable iff up to coordinates $f\in N_1$; $f$ is unstable iff up to coordinates $f\in U_3$. ll. 378–386. Deps: M2.5, M3.3, M3.4, M0.5. Uses HM in one direction. Size about 40. *Proved in `Families/Reduce.lean`.*

```text
-- not compiled
theorem not_stable_iff_N1 (hf : f ≠ 0) : ¬ Stable f ↔ ∃ h, SameOrbit f h ∧ InN1 h
theorem not_semistable_iff_U3 (hf : f ≠ 0) : ¬ Semistable f ↔ ∃ h, SameOrbit f h ∧ InU3 h
```

**M3.6 Transport of singular points.** Singular points move with the coordinates: $p$ is singular for $g\cdot f$ iff $p\cdot g$ is singular for $f$. Deps: M0.1. The value part is *proved in a draft*; the partial derivatives need the chain rule $\partial_i(\mathrm{subst}\,g\,f)=\sum_j g_{ij}\,\mathrm{subst}\,g\,(\partial_jf)$, *Proved in `Singular/Cone.lean`*. Copied from `notes/lean-drafts/Transport.lean`:

```lean
lemma eval_subst (g : Matrix (Fin 4) (Fin 4) k) (p : Fin 4 → k) (f : MvPolynomial (Fin 4) k) :
    eval p (subst g f) = eval (p ᵥ* g) f := by
```

**M3.7 Transport of type $A_n$.** *Proved in a draft* (`Transport.lean`). l. 123. Deps: M0.2. Copied from `notes/lean-drafts/Transport.lean`:

```lean
lemma localEq_smul (M : Matrix (Fin 4) (Fin 4) k) (g : SL(4, k)) (f : CubicForm k) :
    localEq M (g • f) = localEq (M * (g : Matrix (Fin 4) (Fin 4) k)) f := by
  simp only [localEq, smul_val, subst_mul, AlgHom.comp_apply]
```

```lean
lemma isTypeA_smul (n : ℕ) (g : SL(4, k)) (f : CubicForm k) (p : Fin 4 → k) :
    IsTypeA n (g • f) p ↔ IsTypeA n f (p ᵥ* (g : Matrix (Fin 4) (Fin 4) k)) := by
```

For a general invertible matrix the same identity `localEq M (subst g f) = localEq (M * g) f` follows from `subst_mul`; state it that way for M4.

**M3.8 A singular point can be moved to $[0:0:0:1]$.** If `SingularAt f p`, there is an invertible $M_0$ with $M_0$`3` $=p$ such that $f'=\mathrm{subst}\,M_0\,f$ has the form $w\,Q(x,y,z)+c(x,y,z)$. ll. 360–365. Deps: M3.6. Proof: extend $p$ to a matrix with bottom row $p$; then $[0:0:0:1]$ is singular for $f'$, so the coefficients of $w^3,xw^2,yw^2,zw^2$ vanish. Size about 40. *Proved in `Singular/Cone.lean`.*

### M4. Power series and the types $A_1$, $A_2$

Replaces ll. 185–233. Size 600–900 lines; the audit's simplification of the negative direction (M4.6) lowers it. Risk **medium to high**. No axioms. Depends only on M0 and M3.2, M3.6–M3.8.

**As built.** Three proofs in the library are shorter than the ones below. In M4.2 the remainder is $Z^d u$ with $u\in S$ instead of a series in $Z$ alone. In M4.3 injectivity comes from surjectivity, because $S$ is Noetherian. M4.6 to M4.8 restrict power series to lines through the origin (`jet`), which gives the comparison of quadratic parts and the degree-three relation without unique factorization (`exists_comparison`).

**M4.1 Decomposition of a series.** Every $p\in S$ is uniquely $p=X\,\beta(p)+Y\,\alpha(p)+p(0,0,Z)$ with $\alpha(p)\in k[[Y,Z]]$ and $\beta(p)\in S$; and if $p\in\mathfrak m^j$ with $j\ge1$ then $\alpha(p),\beta(p)\in\mathfrak m^{j-1}$. Deps: none. Proof: define $Y\alpha(p)=p(0,Y,Z)-p(0,0,Z)$ and $X\beta(p)=p-p(0,Y,Z)$ coefficientwise. Consequence: a series with zero constant term lies in $(X,Y,Z)$, which fills the one `sorry` of `Poly.lean`. Size about 100. *Proved in `Singular/Series.lean`.*

**M4.2 Lemma F (fixed point).** Let $h\in\mathfrak m^2$ with quadratic part $sZ^2$, $s\in k$. There are $a,b\in\mathfrak m^2$ and $r\in k[[Z]]$ with $XY+h=(X+a)(Y+b)+r$ and $r\equiv h(0,0,Z)\pmod{Z^4}$. Deps: M4.1.

*Proof.* Solve $a=\alpha(h-ab)$, $b=\beta(h-ab)$ by iteration from $(a_0,b_0)=(0,0)$. Since $\alpha(sZ^2)=\beta(sZ^2)=0$ and $h-sZ^2\in\mathfrak m^3$, the first step lies in $\mathfrak m^2$, and all iterates stay in $\mathfrak m^2$. If $a_n-a_{n-1},\,b_n-b_{n-1}\in\mathfrak m^j$, then
$$a_nb_n-a_{n-1}b_{n-1}=(a_n-a_{n-1})b_n+a_{n-1}(b_n-b_{n-1})\in\mathfrak m^{j+2},$$
so the next differences lie in $\mathfrak m^{j+1}$. Hence the coefficients stabilize and the limit $(a,b)$ solves the equations. Put $r=(h-ab)(0,0,Z)$. By M4.1, $h-ab=Xb+Ya+r$, so $h=Xb+Ya+ab+r$, which is the identity. Finally $ab\in\mathfrak m^4$. ∎

The algebraic identity is compiled; the convergence was checked on paper and numerically up to degree 7. Copied from `notes/lean-drafts/Poly.lean`:

```lean
example {R : Type*} [CommRing R] (X Y a b r h : R) (H : h = X*b + Y*a + a*b + r) :
    X*Y + h = (X+a)*(Y+b) + r := by subst H; ring
```

API: either define the coefficients by recursion on the degree, or use the `IsAdicComplete` instance for `MvPowerSeries`. Size about 150. *Proved in `Singular/Series.lean`.*

**M4.3 Lemma G (change of coordinates).** If $x_1,x_2,x_3\in\mathfrak m$ have linearly independent linear parts, then $X_i\mapsto x_i$ is a $k$-algebra automorphism of $S$. Deps: none.

*Proof.* The substitution is `MvPowerSeries.substAlgHom`. Injective: if $p\neq0$ has lowest homogeneous part $p_d$, the degree-$d$ part of the image is $p_d$ evaluated on the linear parts, which is nonzero. Surjective: `surjective_of_mk_map_comp_surjective` (`RingTheory/AdicCompletion/Functoriality.lean`) with the adic completeness of $S$. No formal inverse function theorem was found in mathlib or Tau Ceti. ∎

Size about 120. *Proved in `Singular/Series.lean`.*

**M4.4 Roots of units.** A series $u\in S$ (or in $k[[Z]]$) with $u(0)\neq0$ has an $n$-th root for $n\ge1$. l. 214, l. 218. Deps: M4.1. Proof: Hensel, `HenselianRing.is_henselian` with `IsAdicComplete.henselianRing`, starting from an $n$-th root of $u(0)$. *Compiled with one `sorry`* (membership in the ideal of the variables). Copied from `notes/lean-drafts/Poly.lean`: *Proved in `Singular/Series.lean`.*

```lean
example {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) (hn : 0 < n)
    (u : MvPowerSeries (Fin 3) k) (hu : MvPowerSeries.constantCoeff u ≠ 0) : ∃ v, v ^ n = u := by
```

**M4.5 Positive criteria.** Let `subst M f` $=w\,Q+c$ with $M$ invertible. Then the local equation of the chart $M$ is $Q+c$, and:

1. if $\mathrm{rank}\,Q=3$, then `IsTypeA 1 f (M 3)`;
2. if $\mathrm{rank}\,Q=2$ and $c$ does not vanish on the kernel line of $Q$, then `IsTypeA 2 f (M 3)`. In the normal form $Q=XY$ this says that the coefficient $e$ of $Z^3$ in $c$ is nonzero.

ll. 364–367, ll. 224–233. Deps: M3.2, M4.1–M4.4.

*Proof.* A linear change of $X,Y,Z$ (an automorphism of $S$) brings $Q$ to $XY+Z^2$ or $XY$. In case 1, apply Lemma F to $h=Z^2+c$ ($s=1$): $r\equiv Z^2+c(0,0,Z)\pmod{Z^4}$, so $r=Z^2u$ with $u(0)=1$. With $v^2=u$ put $X'=X+a$, $Y'=Y+b$, $Z'=vZ$. These have linear parts $X,Y,Z$, and the local equation is $X'Y'+Z'^2$. Lemma G gives $S/(XY+Z^2)\cong S/(Q+c)$. In case 2, apply Lemma F to $h=c$ ($s=0$): $r\equiv eZ^3\pmod{Z^4}$, so $r=Z^3u$ with $u(0)=e\neq0$; take $v^3=u$ and argue in the same way. ∎

Because the chart is chosen with bottom row equal to the given representative, no scaling lemma for $p$ is needed. Size about 120. *Proved in `Singular/Positive.lean`.*

```text
-- not compiled; dehom := aeval ![X 0, X 1, X 2, 1]
lemma isTypeA_one_of_rank_three (M) (hM : IsUnit M.det) (Q c) (hQ : Q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
  (h : dehom (subst M f.1) = Q + c) (hr : Q is equivalent to X 0 * X 1 + X 2 ^ 2) : IsTypeA 1 f (M 3)
lemma isTypeA_two_of_rank_two ... (hr : Q ∘ L = X 0 * X 1) (he : coefficient of Z^3 in c ∘ L ≠ 0) : IsTypeA 2 f (M 3)
```

**M4.6 Shape of every chart at a singular point.** Let $f'=\mathrm{subst}\,M_0\,f=w\,Q+c$ as in M3.8 and $p=M_0$`3`. For every chart $M$ with $M$`3` $=p$,
$$\mathrm{localEq}\;M\;f=(1+\ell)\,Q(L)+c(L),$$
where $\ell$ is a linear form and $L=(L_0,L_1,L_2)$ are linearly independent linear forms. Deps: M3.8. Proof: $N=MM_0^{-1}$ has bottom row $(0,0,0,1)$, and `localEq M f = localEq N f'`; under $N$, $x,y,z$ become linear forms $L_j$ in $X,Y,Z$ with invertible matrix, and $w$ becomes $1+\ell$. This replaces chart independence in the negative direction. Size about 60. *Proved in `Singular/Negative.lean`.*

**M4.7 Negative criterion, degree 2.** In the situation of M4.6, if `IsTypeA n f p` with $n\ge1$, then $\mathrm{rank}\,Q$ equals the rank of the quadratic part of $XY+Z^{n+1}$, that is $3$ for $n=1$ and $2$ for $n\ge2$. Hence: rank $Q\le2$ excludes $A_1$, and rank $Q\le1$ excludes $A_2$ (ll. 366–367, ll. 390–392). Deps: M4.6.

*Proof.* Put $g'=XY+Z^{n+1}$, let $g$ be the local equation and $e\colon S/(g')\cong S/(g)$. Both rings are local, so lifts $x_i$ of the images of $X,Y,Z$ lie in $\mathfrak m$. Since $g,g'\in\mathfrak m^2$, the isomorphism induces an isomorphism $\mathfrak m/\mathfrak m^2\to\mathfrak m/\mathfrak m^2$, so the linear parts $\ell_i$ are independent. Because $g'$ is a polynomial, $x_1x_2+x_3^{n+1}=ug$ for some $u\in S$. In degree 2, $Q_{g'}(\ell_1,\ell_2,\ell_3)=u(0)\,Q(L)$. The left side is nonzero, so $u(0)\neq0$, and the two quadratic forms have the same rank. ∎

Only the polynomial $g'$ is transported, so continuity of $e$ is never needed. Size about 100. *Proved in `Singular/Negative.lean`.*

**M4.8 Negative criterion, degree 3.** Let $f'=w\,XY+c$ (in the variables $x,y,z,w$) with no $z^3$ term in $c$. Then `¬ IsTypeA 2 f p`. ll. 388–390. Deps: M4.6, M4.7.

*Proof.* By M4.6 and a linear automorphism of $S$ sending $L_i$ to $X,Y,Z$, we may take $g=(1+\ell)XY+c(X,Y,Z)$ with no $Z^3$ term, so $g(0,0,Z)=0$. As in M4.7 with $n=2$, $x_1x_2+x_3^3=ug$ and $\ell_1\ell_2=u(0)XY\neq0$. By unique factorization, after swapping $x_1,x_2$ if necessary, $\ell_1\in kX$ and $\ell_2\in kY$. Set $X=Y=0$: then $x_1,x_2\in Z^2k[[Z]]$, so $x_1x_2\in Z^4k[[Z]]$. Independence of the $\ell_i$ gives $x_3(0,0,Z)=\gamma Z+O(Z^2)$ with $\gamma\neq0$. The right side vanishes, and the coefficient of $Z^3$ on the left is $\gamma^3$. Contradiction. ∎

Size about 80. *Proved in `Singular/Negative.lean`.*

**M4.9 $A_1$ and $A_2$ exclude each other.** At a singular point, `IsTypeA 1 f p` and `IsTypeA 2 f p` cannot both hold. (Added by the audit; needed because `IsTypeA` may use different charts.) Deps: M3.8, M4.7. Proof: by M4.7 they force $\mathrm{rank}\,Q=3$ and $\mathrm{rank}\,Q=2$. Size about 20. *Proved in `Singular/Negative.lean`.*

```text
-- not compiled
lemma not_isTypeA_two_of_isTypeA_one (hs : SingularAt f p) (h1 : IsTypeA 1 f p) : ¬ IsTypeA 2 f p
```

### M5. Theorem A

Size about 300 lines. Risk low. Axiom HM.

**M5.1 Stability part.** For $f\neq0$: $f$ is stable iff every singular point is of type $A_1$. ll. 377–383. Deps: M3.2, M3.5, M3.8, M4.5, M4.7. *Proved in `TheoremA.lean`.*

*Proof.* Suppose $f$ is not stable. By M3.5, up to coordinates $f'=wx\,\ell(x,y,z)+c$. Its point $[0:0:0:1]$ is singular with $Q=x\ell$ of rank at most 2, so it is not of type $A_1$ (M4.7); transport back by M3.6 and M3.7. Conversely let $p$ be a singular point not of type $A_1$. By M3.8 and M4.5, $\mathrm{rank}\,Q\le2$, so $Q$ is a product of two linear forms (M3.2). After a change of $x,y,z$, $Q=x\,\ell$, so up to coordinates $f\in N_1$, and $f$ is not stable (M3.5; this direction uses no axiom). ∎

**M5.2 Semistability part.** For $f\neq0$: $f$ is semistable iff every singular point is of type $A_1$ or $A_2$. ll. 385–397. Deps: M3.2, M3.4, M3.5, M3.8, M4.5, M4.7, M4.8. *Proved in `TheoremA.lean`.*

*Proof.* Suppose $f$ is unstable. By M3.5, up to coordinates $f'=w\,q(x,y)+c(x,y,z)$ with no $z^3$ term, and $[0:0:0:1]$ is singular. If $q$ has rank 2, a change of $x,y$ gives $q=xy$ and keeps the coefficient of $z^3$ zero; the point is not $A_2$ (M4.8) and not $A_1$ (M4.7). If $q$ has rank at most 1, it is neither (M4.7). Conversely let $p$ be a singular point of neither type. In the form of M3.8, $\mathrm{rank}\,Q\le2$ by M4.5(1). If the rank is 2, take $Q=xy$; then $c$ has no $z^3$ term by M4.5(2), so $f\in U_3$ up to coordinates. If the rank is at most 1, take $Q=ax^2$; then $f\in U_2$, hence $U_3$ by M3.4. In both cases $f$ is unstable. ∎

**M5.3 Theorem A.** ll. 369–376. Deps: M5.1, M5.2. *Proved in `TheoremA.lean`.* Copied from `notes/lean-drafts/Targets.lean`:

```lean
theorem thmA [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hf : f ≠ 0) :
    (Stable f ↔ ∀ p, SingularAt f p → IsTypeA 1 f p) ∧
    (Semistable f ↔ ∀ p, SingularAt f p → IsTypeA 1 f p ∨ IsTypeA 2 f p) := sorry
```

Expected axioms: `hilbert_mumford` and the three standard ones.

### M6. Theorem B

Size about 300 lines. Risk low. Axioms HM and Q.

**M6.1 Proposition `degenerate`.** If $f$ is semistable and not stable, then $f_0$ lies in the closure of the orbit of $f$: `InOrbitClosure f f₀`. ll. 424–442. Deps: M0.4, M0.6, M2.3, M3.4, M3.5.

*Proof.* By M3.5, up to coordinates $f'=wx\,\ell(x,y,z)+c(x,y,z)$. If $\ell\in kx$, then $f'=\alpha\,wx^2+c$ lies in $U_2$, hence $f$ is unstable (M3.4, M3.5), which is impossible. So $x,\ell$ are independent, and a change of $y,z$ makes $\ell=y$: $f'=wxy+c(x,y,z)$. If the coefficient $e$ of $z^3$ were zero, then $f'\in U_3$. So $e\neq0$. Now exchange $z$ and $w$ and rescale $w$ (M2.3 allows any invertible matrix): $f''=xyz+c''(x,y,w)$ with coefficient of $w^3$ equal to $1$. Let $\rho(t)=\mathrm{diag}(t,t,t^{-2},1)\in\mathrm{SL}_4$. The monomials $xyz$ and $w^3$ have weight $0$, and every other cubic monomial in $x,y,w$ has positive weight. So `HasLimit ρ f'' f₀`. By `evalAt_limit` (M0.6), a homogeneous polynomial vanishing on the orbit of $f''$ vanishes at $f_0$; then M0.4 returns to $f$. ∎

The exchange of $z$ and $w$ is this blueprint's way of landing directly on $xyz+w^3$; the article uses $\lambda=(1,1,0,-2)$ and $xyw+z^3$. Size about 90. *Proved in `Degenerate.lean`.*

```text
-- not compiled
theorem degenerate [IsAlgClosed k] [CharZero k] (f : CubicForm k) (hs : Semistable f) (hn : ¬ Stable f) :
    InOrbitClosure f (f₀ : CubicForm k)
```

**M6.2 Singular points of $f_0$.** They are exactly the nonzero multiples of $e_1,e_2,e_3$, all of type $A_2$. l. 74, ll. 420–422, l. 504. Deps: M4.5. Proof: the partials are $yz,xz,xy,3w^2$, so $w=0$ and two of $x,y,z$ vanish. At $p=c\,e_3$ take the chart with rows $e_1,e_2,e_4,c\,e_3$: the local equation is $cXY+Z^3$, and M4.5(2) applies; similarly for the other two. No axiom. *Proved in `TheoremB.lean`.* Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- `f₀` has exactly the three singular points `e₁,e₂,e₃`, all of type `A₂`. -/
theorem thmB_f₀_sing [IsAlgClosed k] [CharZero k] :
    (∀ p : Fin 4 → k, SingularAt (f₀ : CubicForm k) p ↔
      ∃ (i : Fin 3) (c : k), c ≠ 0 ∧ p = c • Pi.single i.castSucc 1) ∧
    ∀ p : Fin 4 → k, SingularAt (f₀ : CubicForm k) p → IsTypeA 2 (f₀ : CubicForm k) p := sorry
```

**M6.3 $f_0$ is semistable and not stable.** Deps: M5.3, M6.2, M4.9. Proof: semistable by Theorem A. Not stable because $\mathrm{diag}(a,a^{-1},1,1)$ fixes $f_0$ for all $a\neq0$, so `projStab f₀` is infinite (or by M4.9). *Proved in `TheoremB.lean`.*

**M6.4 The orbit of $f_0$ is closed (without Borel).** ll. 444–453. Deps: M0.4, M6.1, M6.3. Uses Q. *Proved in `TheoremB.lean`* (`Check.lean`; its only project axiom is `mumford_quotient`). Copied from `notes/lean-drafts/Check.lean` (the article number in its docstring is off: `degenerate` is in the article's §5):

```lean
/-- **Borel is not needed.** If every strictly semistable form degenerates to `f₀` (article Prop.
4.1) then the orbit of `f₀` is closed, using only the quotient theorem. -/
theorem closedOrbit_of_degenerate [IsAlgClosed k] [CharZero k] (f₀ : CubicForm k)
    (hss : Semistable f₀) (hns : ¬ Stable f₀)
    (hdeg : ∀ f : CubicForm k, Semistable f → ¬ Stable f → InOrbitClosure f f₀) :
    ClosedOrbit f₀ := by
  obtain ⟨hclosed, hsat⟩ := mumford_quotient k
  obtain ⟨q, ⟨hq, hqc⟩, he⟩ := hclosed f₀ hss
  have hqs : ¬ Stable q := fun h => hns (hsat q f₀ h hss fun d P h1 h2 => (he d P h1 h2).symm)
  exact hqc.of_sameOrbit (hqc f₀ hss (hdeg q hq hqs))
```

*Proof.* Let $q$ be a polystable point over $\pi(f_0)$. If $q$ were stable, $f_0$ would be stable by saturation. So $q$ is strictly semistable, hence $f_0$ is in the closure of the orbit of $q$ (M6.1). That orbit is closed, so $f_0$ lies in it. ∎ Apply it with `hdeg` from M6.1.

**M6.5 Theorem B, orbit form.** ll. 444–457. Deps: M6.1, M6.3, M6.4. Proof: M6.3 and M6.4; if $f$ is polystable and not stable, then $f_0$ is in its orbit closure (M6.1), so `SameOrbit f f₀`, and symmetry gives the claim. *Proved in `TheoremB.lean`.* Copied from `notes/lean-drafts/Targets.lean`:

```lean
theorem thmB_orbit [IsAlgClosed k] [CharZero k] :
    Polystable (f₀ : CubicForm k) ∧ ¬ Stable (f₀ : CubicForm k) ∧
    ∀ f : CubicForm k, Polystable f → ¬ Stable f → SameOrbit f₀ f := sorry
```

**M6.6 Theorem B, boundary.** $\overline M$ has exactly one point that is not the image of a stable form. ll. 459–466. Deps: M0.7, M6.1, M6.3. Uses Q. Proof: if $f$ is semistable and not stable, `GITEquiv f f₀` by M6.1 and M0.7; a stable $f$ is not equivalent to $f_0$, by saturation. *Proved in `TheoremB.lean`.* Copied from `notes/lean-drafts/Targets.lean`:

```lean
theorem thmB_boundary [IsAlgClosed k] [CharZero k] (h₀ : Semistable (f₀ : CubicForm k)) :
    {q : Mbar k | ∀ f, Quotient.mk (gitSetoid k) f = q → ¬ Stable f.1} =
      {Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩} ∧
    ∀ f : CubicForm k, ∀ hf : Semistable f,
      (Quotient.mk (gitSetoid k) ⟨f, hf⟩ = Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩ ↔
        ∃ p, SingularAt f p ∧ IsTypeA 2 f p) := sorry
```

**M6.7 The fibre over $o$.** A nonzero $f$ is semistable with $\pi(f)=o$ iff all its singular points are $A_1$ or $A_2$ and at least one is $A_2$. ll. 466–468. Deps: M4.9, M5.3, M6.1, M6.6, M0.7. Proof: if $\pi(f)=o$, then $f$ is not stable (saturation), so by Theorem A some singular point is not $A_1$, and all are $A_1$ or $A_2$. Conversely an $A_2$ point is not $A_1$ (M4.9), so $f$ is not stable, and semistable by Theorem A; apply M6.1 and M0.7. *Proved in `TheoremB.lean`* (added by the audit, because `thmB_boundary` assumes semistability). Copied from `notes/lean-drafts/CTargets.lean`:

```lean
theorem thmB_fibre [IsAlgClosed k] [CharZero k] (h₀ : Semistable (f₀ : CubicForm k))
    (f : CubicForm k) (hf : f ≠ 0) :
    (∃ hs : Semistable f, Quotient.mk (gitSetoid k) ⟨f, hs⟩ = Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩) ↔
      (∀ p, SingularAt f p → IsTypeA 1 f p ∨ IsTypeA 2 f p) ∧ ∃ p, SingularAt f p ∧ IsTypeA 2 f p :=
  sorry
```

**M6.8 Bridge to `Proj` (optional).** A graded ring structure on the invariants, finite generation (Tau Ceti has it for Hopf coactions) and the identification of closed points of `Proj` with `Mbar k`. Rough size 400–800 lines. Not planned now; consequently Theorem B is a statement about the set of points, and nothing is proved about $\overline M$ as a projective variety.

### M7. Theorem C, elementary part

Size about 1200 lines. Risk medium. M7.1–M7.7 and M7.13–M7.16 need only M0 (and M6.2's computation of singular points for M7.3). No axioms except HM in M7.11 and M7.12.

**As built.** All items are proved (`thmC_stab`, `thmC_normal`, `thmC_slicestab`, `thmC_sing`, `thmC_over_o`, `thmC_invariants`, `thmC_disc`). M7.8 and M7.9 follow the determinant argument below, so the repair in M7.9 is now compiled. M7.14 was not needed: generation is proved by restricting an invariant to $v_3=0$ and then to $v_2=v_3=0$, and dividing by $A$ and by the restriction of $E_1$. Independence in M7.15 is proved by showing that $(A,B,E_1,E_2)$ takes every value with $B\neq0$.

Write $s=(u,v)\in k^6$, $F_s=$ `sliceAt s`, and $(ax)_j=a_jx_j$ for $j\le3$ with $w$ unchanged.

**M7.1 The torus, $S_3$ and their action on $W$.** ll. 500–505, ll. 550–556. Deps: M0.1. *Done in `Defs/Slice.lean`.* Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- `x_j ↦ a_j x_{σ j}` for `j < 3`, `w ↦ w`. -/
def hMat (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => k) (if i = Fin.last 3 then 1 else 0)
    (fun j' => if i = (σ j').castSucc then a j' else 0) j
```

```lean
/-- The action of `hMat σ a` on `W = k⁶`. -/
def sliceAct (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) : Fin 3 ⊕ Fin 3 → k :=
  Sum.elim (fun i => a (σ.symm i) ^ 3 * s (.inl (σ.symm i)))
    (fun i => a (σ.symm i) ^ 2 * s (.inr (σ.symm i)))

/-- Polynomials on `W` invariant under `H = T ⋊ S₃`. -/
def HInvariant (P : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), ∏ i, a i = 1 →
    ∀ s, eval (sliceAct σ a s) P = eval s P
```

`HInvariant` and `sliceAct` use pairs $(\sigma,a)$ with $\prod a_i=1$.

**M7.2 Equivariance of the slice.** l. 556. Deps: M7.1. *Proved in `Slice/Stabilizer.lean`* (`Eqv.lean`, where the theorem has a prime in its name). Copied from `notes/lean-drafts/Eqv.lean`:

```lean
theorem slice_equivariant' (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1)
    (s : Fin 3 ⊕ Fin 3 → k) :
    subst (hMat σ a) (sliceForm (fun i => s (.inl i)) (fun i => s (.inr i))).1 =
      (sliceForm (fun i => sliceAct σ a s (.inl i)) (fun i => sliceAct σ a s (.inr i))).1 := by
  have e3 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) k) = ∏ j : Fin 3, X (Fin.castSucc j) := by
```

**M7.3 Lemma `stab`.** The stabilizer of $[f_0]$ in $\mathrm{PGL}_4$ is $T\rtimes S_3$. ll. 508–526. Deps: M3.6, M6.2 (first half).

*Proof.* "If": `hMat σ a` with $\prod a_i=1$ fixes $f_0$, and $d\cdot$`hMat` multiplies it by $d^3$. "Only if": let `subst g f₀ = c f₀`. By M3.6, $g$ maps the singular points of $f_0$ among themselves: row $i<3$ of $g$ is a nonzero multiple of a coordinate vector $e_{\tau i}$ with $\tau i<3$, and $\tau$ is a permutation since $g$ is invertible. Hence, with $\sigma=\tau^{-1}$, $g$ acts by $x_j\mapsto a_jx_{\sigma j}+\alpha_jw$ and $w\mapsto dw$. The coefficients of $x_{\sigma0}x_{\sigma1}w$ and its analogues in the image of $f_0$ are $a_0a_1\alpha_2$, $a_0a_2\alpha_1$, $a_1a_2\alpha_0$, which must vanish, so $\alpha=0$. Then the image is $a_0a_1a_2\,xyz+d^3w^3$, so $a_0a_1a_2=c=d^3$ and $g=d\cdot$`hMat σ (a/d)`. ∎

Size about 200. *Done in `Slice/Stabilizer.lean`.* Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- Lemma `stab`: the stabilizer of `[f₀]` in `PGL₄` is `T ⋊ S₃`. -/
theorem thmC_stab [IsAlgClosed k] [CharZero k] (g : Matrix (Fin 4) (Fin 4) k) (hg : IsUnit g.det) :
    (∃ c : k, c ≠ 0 ∧ subst g (f₀ : CubicForm k).1 = C c * (f₀ : CubicForm k).1) ↔
      ∃ (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), d ≠ 0 ∧ ∏ i, a i = 1 ∧
        g = d • hMat σ a := sorry
```

**M7.4 Lemma `normal`.** $V=\mathfrak{gl}_4\cdot f_0\oplus W$. ll. 528–548. Deps: M0.1. Proof: $\mathfrak{gl}_4\cdot f_0$ is spanned by $x_i\partial_jf_0$, with partials $yz,xz,xy,3w^2$, that is by the $14$ monomials divisible by $yz$, $xz$, $xy$ or $w^2$; the remaining six are $x^3,y^3,z^3,x^2w,y^2w,z^2w$. Size about 100. *Done in `Slice/Normal.lean`.* (The statement gives the direct sum of subspaces; $H$-stability and the identification with the normal space are not stated.) Copied from `notes/lean-drafts/CTargets.lean`:

```lean
theorem thmC_normal [CharZero k] :
    let T := Submodule.span k (Set.range fun ij : Fin 4 × Fin 4 =>
      (X ij.1 * pderiv ij.2 (f₀ : CubicForm k).1 : MvPolynomial (Fin 4) k))
    let W := Submodule.span k (Set.range fun s : Fin 3 ⊕ Fin 3 => (Sum.elim
      (fun i => X i.castSucc ^ 3) (fun i => X i.castSucc ^ 2 * X 3) s : MvPolynomial (Fin 4) k))
    Disjoint T W ∧ T ⊔ W = homogeneousSubmodule (Fin 4) k 3 := sorry
```

**M7.5 Proposition `slicestab`(a), closedness.** Suppose $(u_i,v_i)\neq(0,0)$ for all $i$. If $s'$ satisfies every polynomial equation that holds on $H\cdot s$, then $s'\in H\cdot s$. ll. 628–634. Deps: M7.1.

*Proof.* The orbit $H\cdot s$ is the union of the six torus orbits $T\cdot(\sigma s)$. If for each $\sigma$ some $P_\sigma$ vanished on $T\cdot(\sigma s)$ and not at $s'$, then $\prod P_\sigma$ would contradict the hypothesis. So we may assume (replacing $s$ by $\sigma s$) that $s'$ satisfies all equations of $T\cdot s$; in particular $P(s')=P(s)$ for every $T$-invariant $P$.
1. Choose $m_i\in\{u_i^2,v_i^3\}$ with $m_i(s)\neq0$. Both choices scale by $a_i^6$, so $m_1m_2m_3$ is invariant, and every $m_i(s')\neq0$.
2. Replacing one factor $m_i$ by the other choice is again invariant. Hence $(u_i'^2,v_i'^3)=\lambda_i(u_i^2,v_i^3)$ with $\lambda_i=m_i(s')/m_i(s)\neq0$. Using that $\eta\mapsto(\eta^3,\eta^2)$ is a bijection from sixth roots of unity to pairs (square root, cube root of unity), one finds $a_i$ with $a_i^6=\lambda_i$, $u_i'=a_i^3u_i$, $v_i'=a_i^2v_i$. Then $\zeta=a_1a_2a_3$ satisfies $\zeta^6=1$.
3. $a_i$ may be changed by a cube root of $1$ if $v_i=0$ and by a sign if $u_i=0$. If no $v_i$ vanishes, the invariant $v_1v_2v_3$ gives $\zeta^2=1$; if no $u_i$ vanishes, $u_1u_2u_3$ gives $\zeta^3=1$. In each of the four cases the allowed changes make $\zeta=1$. ∎

Size about 90. *Done in `Slice/Orbits.lean`.*

**M7.6 Proposition `slicestab`(a), finiteness.** Under the same hypothesis only finitely many $(\sigma,a)$ with $\prod a_i=1$ fix $s$. l. 628. Deps: M7.1. Proof: for fixed $\sigma$ each $a_j$ satisfies $a_j^3u_j=u_{\sigma j}$ and $a_j^2v_j=v_{\sigma j}$ with $(u_j,v_j)\neq(0,0)$, so it has finitely many values. Size about 30. *Done in `Slice/Orbits.lean`.*

**M7.7 Proposition `slicestab`(b).** If $(u_i,v_i)=(0,0)$ for some $i$, then $0$ lies in the closure of $H\cdot s$. ll. 636–638. Deps: M7.1. Proof: say $i=1$ and $\mu(t)=\mathrm{diag}(t^{-2},t,t,1)$. For any $P$ vanishing on the orbit, $t\mapsto P(\mu(t)s)$ is a polynomial vanishing on $k^\times$, hence at $t=0$, where it equals $P(0)$. Size about 30. *Done in `Slice/Orbits.lean`.*

M7.5–M7.7 together are the following. *Statement only.* Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- Prop. `slicestab` (a), (b). -/
theorem thmC_slicestab [IsAlgClosed k] [CharZero k] (s : Fin 3 ⊕ Fin 3 → k) :
    ((∀ i, (s (.inl i), s (.inr i)) ≠ (0, 0)) →
      (∀ s', (∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
          (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval s' P = 0) →
        ∃ σ a, ∏ i, a i = 1 ∧ s' = sliceAct σ a s) ∧
      {h : Equiv.Perm (Fin 3) × (Fin 3 → k) | ∏ i, h.2 i = 1 ∧ sliceAct h.1 h.2 s = s}.Finite) ∧
    ((∃ i, (s (.inl i), s (.inr i)) = (0, 0)) →
      ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
        (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval 0 P = 0) := sorry
```

**M7.8 The determinant.** There is $\theta_0\in k[u,v]$ with $\theta_0(0)\neq0$ such that, if $\theta_0(s)\neq0$, every singular point $p$ of $F_s$ satisfies $p_i\neq0$ and $p_i^2\neq(C_jC_k)(p)$ for some $i\le3$, where $C_j=3u_jx_j+2v_jw$ and $\{i,j,k\}=\{1,2,3\}$. ll. 667–690. Deps: M0.1.

*Proof.* Let $G_1,\dots,G_7$ be the four partials of $F_s$ and the three cubics $K_i=x_i\,(x_i^2-C_jC_k)$. A common zero is exactly a singular point violating the conclusion (use Euler's formula, characteristic $0$). At $s=0$ they are $yz,xz,xy,3w^2,x^3,y^3,z^3$. Each of the $35$ monomials of degree $4$ is a multiple of one of these: it is divisible by $w^2$, or has degree at least $3$ in $x,y,z$ and then is divisible by one of $yz,xz,xy$ or by a cube. For each monomial $m$ choose such a form $G_{j(m)}$ and a monomial $\nu_m$ such that $m$ is $\nu_m$ times the monomial that $G_{j(m)}$ reduces to at $s=0$. Let $\mathsf M(s)$ be the $35\times35$ matrix whose row $m$ lists the coefficients of $\nu_mG_{j(m)}$, and $\theta_0=\det\mathsf M$. Then $\mathsf M(0)$ is diagonal with entries $1$ and $3$. If $\theta_0(s)\neq0$, the forms $\nu_mG_{j(m)}$ span all quartics, so a common zero $p$ kills all quartic monomials and $p=0$. ∎

The determinant is never expanded. Size about 150. *Done in `Slice/Determinant.lean`.*

**M7.9 An $H$-invariant $\theta$.** There is $\theta\in k[u,v]^H$ with $\theta(0)\neq0$ and $\{\theta\neq0\}\subseteq\{\theta_0\neq0\}$. ll. 683–690. Deps: M7.1, M7.8.

**Warning.** The research report takes the union of the $H$-translates of $\{\theta_0\neq0\}$. That set is $H$-stable but not visibly principal, while the audit's target `thmC_sing` asks for an invariant polynomial. The following argument was supplied while writing this blueprint. It was afterwards checked on paper, line by line, by the orchestrating agent, and found correct; it is **not compiled**.

*Proof.* (i) $\theta_0$ is $T$-invariant. For $a$ with $\prod a_i=1$ one has $F_{as}(x)=F_s(ax)$. Hence $\partial_jF_{as}(x)=a_j(\partial_jF_s)(ax)$ (with $a_4=1$), $C_j(as)(x)=a_j^2\,C_j(s)(ax)$, and $K_i(as)(x)=a_i^{-3}K_i(s)(ax)$. So each of the seven forms satisfies $G_j(as)(x)=\chi_j(a)\,G_j(s)(ax)$, and the coefficient of $\mu$ in $\nu_mG_{j(m)}(as)$ is $\chi_{j(m)}a^{-\nu_m}a^{\mu}$ times that in $\nu_mG_{j(m)}(s)$. Thus $\mathsf M(as)=D_1(a)\,\mathsf M(s)\,D_2(a)$ with diagonal $D_1,D_2$, and $\theta_0(as)=c(a)\,\theta_0(s)$. At $s=0$ this reads $\theta_0(0)=c(a)\,\theta_0(0)$, so $c(a)=1$.
(ii) Put $\theta(s)=\prod_{\sigma\in S_3}\theta_0(\sigma s)$. It is $T$-invariant since $\sigma$ normalizes $T$, and $S_3$-invariant since it permutes the factors. $\theta(0)=\theta_0(0)^6\neq0$, and $\theta(s)\neq0$ implies $\theta_0(s)\neq0$. ∎

Size about 60. *Done in `Slice/Determinant.lean`.*

**M7.10 Proposition `sing`: the singular points.** If $\theta(s)\neq0$, the singular points of $F_s$ are exactly the nonzero multiples of $e_i+\tau e_4$ with $P_i(\tau)=P_i'(\tau)=0$, where $P_i(\tau)=\tau^3+v_i\tau+u_i$. For each $i$ there is no such $\tau$ if $\Delta_i=4v_i^3+27u_i^2\neq0$ and exactly one if $\Delta_i=0$. ll. 658–695. Deps: M7.8, M7.9.

*Proof.* By symmetry let $p$ be singular with $p_1\neq0$ and $p_1^2\neq(C_2C_3)(p)$. The equations $\partial_yF=xz+yC_2=0$ and $\partial_zF=xy+zC_3=0$ give $y\,(x^2-C_2C_3)=0$, so $y=0$ and then $z=0$. Scale to $p=[1:0:0:\tau]$: here $F=P_1(\tau)$, $\partial_wF=P_1'(\tau)$, $\partial_yF=\partial_zF=0$, and by Euler $\partial_xF=3P_1-\tau P_1'$. Conversely these points are singular. For $\Delta$: a common root of $P,P'$ forces $4v^3+27u^2=0$ (compiled in `Poly.lean`); if $\Delta=0$, the common root is $\tau=0$ when $v=0$ (then $u=0$) and $\tau=-3u/(2v)$ otherwise, and it is unique. ∎

The first implication and the discriminant implication are compiled. Copied from `notes/lean-drafts/Poly.lean`:

```lean
example {k : Type*} [Field k] (x y z A B : k) (hx : x ≠ 0) (h1 : x*z + y*A = 0) (h2 : x*y + z*B = 0)
    (h : x^2 ≠ A*B) : y = 0 ∧ z = 0 := by
```

```lean
example {k : Type*} [Field k] [CharZero k] (u v t : k) (h1 : t^3+v*t+u = 0) (h2 : 3*t^2+v = 0) :
    4*v^3+27*u^2 = 0 := by
```

Size about 100. *Done in `Slice/Singular.lean`.*

**M7.11 Proposition `sing`: the types, and Corollary `slicestable`.** With $\theta(s)\neq0$ and $\tau$ a double root of $P_i$: the point $e_i+\tau e_4$ is of type $A_1$ if $(u_i,v_i)\neq(0,0)$ and of type $A_2$ if $(u_i,v_i)=(0,0)$. $F_s$ is semistable, and stable iff $(u_i,v_i)\neq(0,0)$ for all $i$. ll. 697–713, ll. 641–649. Deps: M4.5, M4.9, M5.3, M7.10. The stability statements use HM.

*Proof.* Take $i=1$ and the chart in which the point $(1,Y,Z,\tau+T)$ has affine coordinates $(Y,Z,T)$. The local equation is
$$YZ+v_2\tau Y^2+v_3\tau Z^2+3\tau T^2+\bigl(u_2Y^3+u_3Z^3+v_2Y^2T+v_3Z^2T+T^3\bigr),$$
of the form $Q+c$. The determinant of the $(Y,Z)$ part of $Q$ is $v_2v_3\tau^2-\tfrac14$, nonzero because $p$ satisfies $x^2\neq C_2C_3$ (it cannot satisfy the condition for $y$ or $z$, since $y=z=0$). Given that $\tau$ is a double root, $\tau=0$ iff $u_1=v_1=0$. If $\tau\neq0$, $Q$ has rank 3: type $A_1$. If $\tau=0$, $Q=YZ$ has rank 2 and $c(0,0,T)=T^3\neq0$: type $A_2$ (M4.5). So all singular points are $A_1$ or $A_2$, and there is an $A_2$ point iff some $(u_i,v_i)=(0,0)$. Conclude by Theorem A and M4.9. ∎

This is the article's second proof of `slicestable` (ll. 710–713). Size about 90. *Done in `Slice/Singular.lean`.* M7.10 and M7.11 together are the following. *Statement only.* Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- Prop. `sing` and Cor. `slicestable`, on one `H`-stable principal open neighbourhood of `0`. -/
theorem thmC_sing [IsAlgClosed k] [CharZero k] :
    ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant θ ∧ constantCoeff θ ≠ 0 ∧
      ∀ u v : Fin 3 → k, eval (Sum.elim u v) θ ≠ 0 →
        (∀ p, SingularAt (sliceForm u v) p ↔ ∃ (i : Fin 3) (τ c : k), c ≠ 0 ∧
          p = c • (Pi.single i.castSucc 1 + Pi.single 3 τ) ∧
          τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0) ∧
        (∀ i, (4 * v i ^ 3 + 27 * u i ^ 2 ≠ 0 →
            ¬ ∃ τ, τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0) ∧
          (4 * v i ^ 3 + 27 * u i ^ 2 = 0 →
            ∃! τ, τ ^ 3 + v i * τ + u i = 0 ∧ 3 * τ ^ 2 + v i = 0)) ∧
        (∀ i τ, τ ^ 3 + v i * τ + u i = 0 → 3 * τ ^ 2 + v i = 0 →
          ((u i, v i) ≠ (0, 0) →
            IsTypeA 1 (sliceForm u v) (Pi.single i.castSucc 1 + Pi.single 3 τ)) ∧
          ((u i, v i) = (0, 0) →
            IsTypeA 2 (sliceForm u v) (Pi.single i.castSucc 1 + Pi.single 3 τ))) ∧
        Semistable (sliceForm u v) ∧
        (Stable (sliceForm u v) ↔ ∀ i, (u i, v i) ≠ (0, 0)) := sorry
```

(It supersedes `thmC_slice` in `Targets.lean`, which does not ask $\theta$ to be invariant.)

**M7.12 Unstable-to-$o$ half of `slicestable`.** If $\theta(s)\neq0$ and some $(u_i,v_i)=(0,0)$, then `GITEquiv (sliceAt s) f₀`. ll. 643, 647–648. Deps: M0.7, M6.1, M7.11. Proof: $F_s$ is semistable and not stable. Uses HM. Not in the drafted statements. *Done in `Slice/Singular.lean`.*

**M7.13 $T$-invariants.** $k[W]^T=\bigoplus_{\varepsilon\in\{0,1\},\,\delta\in\{0,1,2\}}B^\varepsilon A^\delta R$, where $A=v_1v_2v_3$, $B=u_1u_2u_3$, $X_i=v_i^3$, $Y_i=u_i^2$, and $R=\bigoplus_mR_m$ with $R_m$ the polynomials in the $X_i,Y_i$ homogeneous of degree $m$ in each pair $(X_i,Y_i)$. ll. 728–742. Deps: M7.1.

*Proof.* A polynomial is $T$-invariant iff each of its monomials is (distinct characters are independent). The monomial $\prod u_i^{p_i}v_i^{q_i}$ is invariant iff $n=3p_i+2q_i$ does not depend on $i$. Write $p_i=\varepsilon_i+2j_i$, $q_i=\delta_i+3l_i$, so $n=3\varepsilon_i+2\delta_i+6(j_i+l_i)$. The six numbers $3\varepsilon+2\delta$ are $0,2,4,3,5,7$, distinct modulo $6$. So $\varepsilon_i,\delta_i$ and $j_i+l_i$ do not depend on $i$. The sum is direct because the monomials in the six summands are different. ∎

Size about 100. *Done in `Slice/Invariants.lean`.*

**M7.14 $S_3$-invariants of $R$.** Define $E_0,\dots,E_3$ by $\prod(X_i+\sigma Y_i)=\sum E_j\sigma^j$, so $E_0=A^3$, $E_3=B^2$. Then $R^{S_3}=k[E_0,E_1,E_2,E_3]$ and the $E_j$ are algebraically independent. ll. 744–759. Deps: M7.13.

*Proof.* Setting $Y_i=1$ is an $S_3$-equivariant linear bijection from $R_m$ to the polynomials in $X_1,X_2,X_3$ of degree $\le m$ in each variable; it sends $E_3,E_2,E_1,E_0$ to $1,e_1,e_2,e_3$. A symmetric $p$ is $q(e_1,e_2,e_3)$ for a unique $q$ (`MvPolynomial.esymmAlgEquiv`). **Degree bound:** $\deg_{X_1}p$ equals the total degree $N$ of $q$. Indeed, with $\mathsf s=X_2+X_3$ and $\mathsf t=X_2X_3$ we have $e_1=X_1+\mathsf s$, $e_2=X_1\mathsf s+\mathsf t$, $e_3=X_1\mathsf t$, so the coefficient of $X_1^N$ in $p$ is $q_N(1,\mathsf s,\mathsf t)$, where $q_N$ is the top homogeneous part. It is nonzero because $q_N\neq0$ is homogeneous and $\mathsf s,\mathsf t$ are algebraically independent. Hence $N\le m$, and $\sum q_\alpha E_2^{\alpha_1}E_1^{\alpha_2}E_0^{\alpha_3}E_3^{m-|\alpha|}$ is the element of $R_m$ we started from. Algebraic independence: a relation splits into its homogeneous parts (each $E_j$ has degree $(1,1,1)$ in the pairs), and each part dehomogenizes to a relation among $1,e_1,e_2,e_3$, so it is zero. ∎

The degree bound was not found in mathlib. Size about 150. *Not needed: see "As built" above.*

**M7.15 Theorem `local`, algebra.** $k[W]^H=k[A,B,E_1,E_2]$, a polynomial ring. ll. 717–724, ll. 761–768. Deps: M7.13, M7.14.

*Proof.* $A,B$ are $S_3$-invariant and $S_3$ preserves $R$, so by uniqueness of the decomposition of M7.13 an element is $H$-invariant iff every coefficient lies in $R^{S_3}$. Hence $k[W]^H=\bigoplus B^\varepsilon A^\delta k[A^3,B^2,E_1,E_2]=k[A,B,E_1,E_2]$. Independence of $A,B,E_1,E_2$ (a step the audit says must not be skipped): write a relation uniquely as $\sum y_B^{\varepsilon}y_A^{\delta}\,\Phi_{\varepsilon\delta}(y_A^3,y_B^2,y_1,y_2)=0$ with $\varepsilon\le1$, $\delta\le2$. After substitution each $\Phi_{\varepsilon\delta}$ lies in $R$, so by directness $\Phi_{\varepsilon\delta}(E_0,E_3,E_1,E_2)=0$, and M7.14 gives $\Phi_{\varepsilon\delta}=0$. ∎

The research checked the Hilbert series of both sides up to total degree 30. Size about 100. *Done in `Slice/Invariants.lean`.* Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- `![A, B, E₁, E₂]`; `X i = v_i ^ 3`, `Y i = u_i ^ 2`. -/
noncomputable def invGen : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) k :=
  let U : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) k := fun i => X (.inl i)
  let V : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) k := fun i => X (.inr i)
  ![V 0 * V 1 * V 2, U 0 * U 1 * U 2,
    U 0 ^ 2 * V 1 ^ 3 * V 2 ^ 3 + V 0 ^ 3 * U 1 ^ 2 * V 2 ^ 3 + V 0 ^ 3 * V 1 ^ 3 * U 2 ^ 2,
    V 0 ^ 3 * U 1 ^ 2 * U 2 ^ 2 + U 0 ^ 2 * V 1 ^ 3 * U 2 ^ 2 + U 0 ^ 2 * U 1 ^ 2 * V 2 ^ 3]

/-- Theorem `local`: `k[W]^H = k[A,B,E₁,E₂]` is a polynomial ring. -/
theorem thmC_invariants [IsAlgClosed k] [CharZero k] :
    AlgebraicIndependent k (invGen k) ∧
    ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant P ↔ P ∈ Algebra.adjoin k (Set.range (invGen k)) :=
  sorry
```

**M7.16 Discriminant identity.** $\Delta_1\Delta_2\Delta_3=64A^3+432E_1+2916E_2+19683B^2$. ll. 785–788. Deps: M7.15 (definitions only). *Proved in `Slice/Invariants.lean`* (standard axioms only). Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- Discriminant identity: actually proved. -/
theorem thmC_disc : ∏ i : Fin 3, (4 * X (.inr i) ^ 3 + 27 * X (.inl i) ^ 2) =
    64 * invGen k 0 ^ 3 + 432 * invGen k 2 + 2916 * invGen k 3 + 19683 * invGen k 1 ^ 2 := by
  simp [invGen, Fin.prod_univ_three]; ring
```

### M8. Theorem C, Luna part

**Done.** About 5750 lines in `Luna/`, `Defs/Chart.lean` and `Axioms/Luna.lean`. Axioms HM, Q, L. The items below are the plan as it was written before the work; this list says what was built instead.

| Item | As built | File |
|---|---|---|
| M8.1 | The axiom, unchanged from the approved text | `Axioms/Luna.lean` |
| M8.2 | `ChartData`, `ringA`: the functions $P/I^n$ on the forms with $I(f)\neq0$. Smooth because, where a coefficient of $f$ is nonzero, it is a retract of a localized polynomial ring. `chartRing` is its ring of invariants (`κ_bijective`) | `Luna/Functions`, `Chart`, `ChartSmooth`, `InvRings` |
| M8.3 | $\Gamma\times^HW^\circ$ is `ringB θ`, the functions on $\mathrm{GL}_4\times W^\circ$ that are constant on the orbits of $k^\times\times H$. Finitely generated by hand for the torus and by Noether's theorem for $S_3$; smooth because it is homogeneous and smooth somewhere. No general theory of quotients is needed | `Luna/Model`, `Weights`, `PointsB`, `Homog`, `Theta` |
| M8.4, M8.5 | Étale at $[1,0]$ because the tangent map is bijective (`Tangent`, `Kernel`), then the orbit hypotheses | `Luna/EtaleAt`, `Tangent`, `Kernel`, `Hyps` |
| M8.6–M8.8 | `explicitslice`: parts (a), (b), (c) of the article, for an arbitrary $H$-stable open neighbourhood. `exists_inv_nbhd` is the article's $(*)$, proved for this $H$ by averaging, without MFK Cor. 1.2. `thmC_slice_ac` is the audited statement, now a corollary | `Luna/Square`, `Nbhd`, `Onto`, `Fibre`, `Average`, `Slice` |
| M8.9 | `thmC_smooth`, as planned | `Luna/LocalRings`, `Smooth` |
| M8.10 | `thmC_disc_smooth`, following the outline; `thmC_disc_preimage`: near $0$ the preimage of the singular locus is $\{\Delta=0\}$, and the locus is closed in a neighbourhood of $o$ | `Luna/Disc` |
| M8.11 | not done (optional) | |

Two facts that the plan listed as needed were avoided or cheap: finite generation of the invariants of the chart is not used (only that of $k[W]^H$, which is explicit), and $\dim Y=19$ is not used.

Write $\tilde H\subset\mathrm{SL}_4$ for the preimage of $H$: the matrices $d\cdot$`hMat σ a` of determinant 1. On $W$ they act through $(\sigma,a)$, since `subst (d • hMat σ a) F_s` $=d^3F_{(\sigma,a)s}$.

**M8.1 The Luna axiom.** Move `IsRegularAction`, `PointOrbitClosed`, `invMap` and the axiom of §2.3 into the library after approval. Deps: M0. Risk: the approved form may have to change once M8.2–M8.5 are attempted; each change needs new approval.

**M8.2 The chart $X=\pi^{-1}(D_+(I))$.** Take an invariant $I$ of degree $d>0$ with $I(f_0)\neq0$ (exists by M6.3). Let $A$ be the degree-zero part of $k[V][1/I]$. To prove: $A$ is smooth over $k$; the action of $\mathrm{SL}_4$ is regular; $A^{\mathrm{SL}_4}$ is `chartRing d I`; the $k$-points of $A$ are the forms with $I(f)\neq0$ up to scalar; two such points agree on invariants iff `GITEquiv`; and `ClosedOrbit f₀` implies `PointOrbitClosed` for its point. For the last: if $P$ is homogeneous of degree $e$ and vanishes on the orbit of $f_0$, then $P^d/I^e\in A$ vanishes there, hence at $z$. Also needed: $A^{\mathrm{SL}_4}$ is a finitely generated $k$-algebra, so that closed points are $k$-points and are dense in closed sets (used in M8.10, steps 1–3). This is Hilbert's finiteness theorem; it is not among the assumed inputs. Tau Ceti has a version for Hopf coactions, `TauCeti.ComoduleAlgebra.finiteType_coinvariants`, which was read in the source and not elaborated. Deps: M6.4. ll. 580–581. *To do.* The definitions are drafted. Copied from `notes/lean-drafts/CTargets.lean`:

```lean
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
```

**M8.3 The model $Y=\mathrm{SL}_4\times^{\tilde H}W_1$.** Choose $\theta_1\in k[W]^H$ with $\theta_1(0)\neq0$ such that $\theta_1(s)\neq0$ implies $\theta(s)\neq0$ (M7.9) and $I(F_s)\neq0$; for example $\theta_1=\theta\cdot\prod_\sigma I(F_{\sigma s})$, which is $T$-invariant because $\mathrm{diag}(a,1)\in\mathrm{SL}_4$. (The article's ll. 575–578 use MFK Cor. 1.2 to shrink an arbitrary $H$-stable neighbourhood. With invariant $\theta$'s this is not needed; a proof of that corollary for this $H$, about 150–200 lines, is available in the research report §2.4 if the article's general wording is wanted.) Let $W_1=\{\theta_1\neq0\}$ and $B=(k[\mathrm{SL}_4]\otimes k[W_1])^{\tilde H}$. To prove: $B$ is a smooth $k$-algebra of dimension $19$; the $\mathrm{SL}_4$-action is regular; the $k$-points of $B$ are the $\tilde H$-orbits $[\gamma,s]$; $B^{\mathrm{SL}_4}=k[W_1]^H$; and $\varphi[\gamma,s]=\gamma\cdot[F_s]$ is an equivariant algebra map $A\to B$. Deps: M7.2, M7.9, M8.2. ll. 482–485, ll. 582–586. Risk high. *To do.*

**M8.4 $\varphi$ is étale at $y_0=[1,0]$.** The image of the differential is $(\mathfrak{gl}_4\cdot f_0+W)/kf_0=V/kf_0$ (M7.4), and $\dim Y=15+6-2=19=\dim X$. ll. 589–591. Deps: M7.4, M8.3. Risk medium to high (see the warning above). *To do.*

**M8.5 The orbit hypotheses.** The orbit of $y_0$ is $\mathrm{SL}_4\times^{\tilde H}\{0\}$, closed since $\{0\}$ is closed in $W_1$; the orbit of $[f_0]$ is closed (M6.4, M8.2); $\varphi$ is injective on the orbit of $y_0$ because $\tilde H$ is the whole stabilizer of $[f_0]$ (M7.3). ll. 592–595. Deps: M6.4, M7.3, M8.2, M8.3. *To do.*

**M8.6 Theorem `explicitslice`(a).** Apply the axiom to get an invariant $\theta_2$; put $\theta'=\theta_1\theta_2$ (up to powers) and $W^\circ=\{\theta'\neq0\}$. Then $A^{\mathrm{SL}_4}\to k[W]^H_{\theta'}$ is étale and sends $0$ to $o$. ll. 561–563, ll. 597–601. Deps: M8.1–M8.5. *Statement only*, combined with M8.7 below.

**M8.7 Theorem `explicitslice`(c).** For $s\in W^\circ$, the stabilizer of $[F_s]$ is that of $s$ in $H$, and $\mathrm{SL}_4\cdot[F_s]$ is closed iff $H\cdot s$ is. ll. 603–612. Deps: M8.6.

*Outline.* A point of $Y_{\theta'}$ is determined by its image $x$ in $X$ and its image $\zeta$ in $W^\circ/\!/H$ (the pushout square). If $g$ fixes $[F_s]$, then $[g,s]$ and $[1,s]$ have the same $x$ and the same $\zeta$, so they are equal; hence $g\in\tilde H$ fixes $s$. For closedness, with $E$ the fibre of $W^\circ$ over $\zeta$, the square restricts to an equivariant isomorphism $\mathrm{SL}_4\times^{\tilde H}E\cong\pi^{-1}(\bar s\zeta)$; the orbit of $[1,s]$ is closed there iff $H\cdot s$ is closed in $E$, and $E$ is closed in $W$ because $W^\circ$ is saturated. ∎

*Statement only.* Copied from `notes/lean-drafts/Slice.lean`:

```lean
/-- Étale ring map (wrapper that fixes the ring instances). -/
def IsEtaleHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) : Prop := φ.Etale

/-- `F_{u,v}` for `s = (u,v)`. -/
noncomputable def sliceAt (s : Fin 3 ⊕ Fin 3 → k) : CubicForm k :=
  sliceForm (fun i => s (.inl i)) (fun i => s (.inr i))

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
```

```lean
/-- Thm. `explicitslice` (a) and (c), in the chart `D₊(I)` of `Mbar`. The map `ψ` is `s̄` on rings,
pinned down by its values at points. Part (b) (the fibre-product square) is NOT stated here. -/
theorem thmC_slice_ac [IsAlgClosed k] [CharZero k] (d : ℕ) (hd : 0 < d) (I : MvPolynomial Mon3 k)
    (hI : I.IsHomogeneous d) (hinv : IsInvariant I) (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    ∃ θ : invAlg k, constantCoeff θ.1 ≠ 0 ∧
      ∃ hne : ∀ s, eval s θ.1 ≠ 0 → evalAt I (sliceAt s) ≠ 0,
      (∃ ψ : chartRing d I →+* Localization.Away θ, IsEtaleHom (A := chartRing d I) (B := Localization.Away θ) ψ ∧
        ∀ s (hs : eval s θ.1 ≠ 0), (invEval θ s hs).comp ψ = chartEval d I (sliceAt s) (hne s hs)) ∧
      ∀ s, eval s θ.1 ≠ 0 →
        (∀ g : Matrix (Fin 4) (Fin 4) k, IsUnit g.det →
          ((∃ c : k, c ≠ 0 ∧ subst g (sliceAt s).1 = C c * (sliceAt s).1) ↔
            ∃ (e : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), e ≠ 0 ∧ ∏ i, a i = 1 ∧
              sliceAct σ a s = s ∧ g = e • hMat σ a)) ∧
        (ClosedOrbit (sliceAt s) ↔ HClosed s) := sorry
```

**M8.8 Theorem `explicitslice`(b) (statement to be written).** The pushout square $A\to B_{\theta'}$ over $A^{\mathrm{SL}_4}\to (B^{\mathrm{SL}_4})_{\theta'}$, and surjectivity onto $\pi^{-1}(U)$ where $U$ is the image of the étale map (open). ll. 564–566. Deps: M8.6. The pushout is the conclusion of the axiom after shrinking. A statement must name $B$, so it depends on the design of M8.3. **No Lean statement exists.** *To do.*

**M8.9 $\overline M$ is smooth of dimension $4$ at $o$.** ll. 766–767. Deps: M7.15, M8.6. Proof: $k[W]^H\cong k[y_1,\dots,y_4]$, so its local ring at $0$ is regular of dimension $4$. The map from the local ring of $\overline M$ at $o$ is étale, hence a flat local homomorphism with field closed fibre, so the source is regular of the same dimension. API: `TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom` (`RingTheory/RegularLocalRing/Descent.lean`) or `AlgebraicGeometry.Smooth.of_comp_surjective` (Tau Ceti, `AlgebraicGeometry/Morphisms/Smooth/SourceDescent.lean`). Both were read in the source at tag v4.37.0 and not elaborated; adding the dependency is permitted (see the skill file). *Statement only.* Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- `Mbar` is smooth of dimension 4 at `o` (regular local ring; `k` is algebraically closed). -/
theorem thmC_smooth [IsAlgClosed k] [CharZero k] (d : ℕ) (hd : 0 < d) (I : MvPolynomial Mon3 k)
    (hI : I.IsHomogeneous d) (hinv : IsInvariant I) (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    IsRegularLocalRing (LocalRingAt d I f₀ h) ∧ ringKrullDim (LocalRingAt d I f₀ h) = 4 := sorry
```

**M8.10 The locus of singular surfaces is smooth of dimension $3$ at $o$.** ll. 770–791. Deps: M6.3, M7.10, M7.16, M8.6, M8.8.

**Warning (written before the proof).** The article uses parts (b) and (d) of the quotient theorem here (the image $\mathcal D$ of the singular locus is closed; the fibre of a smooth surface is one orbit). Neither part is assumed, and the research and audit give no replacement. The drafted statement defines the ideal as the vanishing ideal of the singular points, so it concerns the closure of $\mathcal D$. The following outline was supplied while writing this blueprint. It was afterwards checked on paper by the orchestrating agent, who found the steps sound provided that $A^{\mathrm{SL}_4}$ is a finitely generated $k$-algebra (see M8.2); it is **not compiled**.

*Outline.* Let $R$ be the local ring at $o$, $R'$ that of $k[W]^H$ at $0$, $J=$ `singIdeal`$\cdot R$, and $\Delta=\Delta_1\Delta_2\Delta_3$. Let $\Sigma$ be the set of points of $X/\!/G$ that are images of singular forms, and $U'=W^\circ/\!/H$, $U$ its image. (1) On closed points, $\psi^{-1}(\Sigma)=\{\Delta=0\}$ in $U'$: if $\Delta(s)=0$ then $F_s$ is singular (M7.10); if $\psi(z)=\pi(x)$ with $x$ singular, the pushout gives a point $[\gamma,s]$ over $(x,z)$ with $\gamma F_s=x$, so $\Delta(s)=0$. (2) Since $U$ is an open neighbourhood of $o$, $J$ is the germ at $o$ of the vanishing ideal of $\Sigma\cap U$. (3) $\psi$ is open, so $\psi^{-1}(\overline{\Sigma\cap U})=\overline{\psi^{-1}(\Sigma\cap U)}=\{\Delta=0\}$. Hence $JR'$ and $(\Delta)$ have the same radical. (4) $R'/JR'$ is essentially étale over the reduced ring $R/J$, hence reduced; and $(\Delta)$ is prime in $R'$ because its linear part $432E_1+2916E_2$ is nonzero. So $JR'=(\Delta)$. (5) $R/J\to R'/(\Delta)$ is flat local with field closed fibre, and the target is regular of dimension $3$; descend as in M8.9. ∎

For openness, `PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation` and `Algebra.HasGoingDown.of_flat` exist in mathlib (found by search, not elaborated). Ascent of reducedness along étale maps has not been searched. *Statement only.* Copied from `notes/lean-drafts/CTargets.lean`:

```lean
/-- Ideal of the locus of singular surfaces in the chart. -/
noncomputable def singIdeal (d : ℕ) (I : MvPolynomial Mon3 k) : Ideal (chartRing d I) :=
  ⨅ (f : CubicForm k) (h : evalAt I f ≠ 0) (_ : ∃ p, SingularAt f p), RingHom.ker (chartEval d I f h)

/-- `R/J` is regular local of dimension `n`. -/
def RegularQuotient (R : Type*) [CommRing R] (J : Ideal R) (n : ℕ) : Prop :=
  IsRegularLocalRing (R ⧸ J) ∧ ringKrullDim (R ⧸ J) = n

/-- The locus of singular surfaces, reduced, is smooth of dimension 3 at `o`. -/
theorem thmC_disc_smooth [IsAlgClosed k] [CharZero k] (d : ℕ) (hd : 0 < d)
    (I : MvPolynomial Mon3 k) (hI : I.IsHomogeneous d) (hinv : IsInvariant I)
    (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    RegularQuotient (LocalRingAt d I f₀ h)
      ((singIdeal d I).map (algebraMap (chartRing d I) (LocalRingAt d I f₀ h))) 3 := sorry
```

**M8.11 First proof of Corollary `slicestable` (optional).** By M7.6, M7.5 and M8.7. ll. 645–649. M7.11 already proves the statement without Luna.

**Not planned.** The final proposition on stable points (ll. 795–806) needs Luna's full slice theorem. It does not follow at once from the fundamental lemma (one also needs $\Gamma\times^{\Gamma_f}$, reductivity of $\Gamma_f$ and an equivariant étale map to the normal space). Also not planned: Corollary `dimension` (ll. 400–408), the examples (ll. 410–416), the splitting lemma for general $n$, and $\overline M\cong\mathbb P(1,2,3,4,5)$, which the article does not use.

## 5. Dependencies and organization of the work

```mermaid
graph TD
  M0[M0 definitions and API] --> M1[M1 maximal families]
  M0 --> M2a[M2.1-M2.3 one-parameter subgroups]
  M1 --> M14[M1.4 normal forms]
  M2a --> M2[M2.4-M2.5 combinatorial, HM]
  M14 --> M2
  M14 --> M3[M3 reduce and transport]
  M2 --> M35[M3.5 normal forms of stability]
  M3 --> M35
  M0 --> M4[M4 power series]
  M3 --> M4
  M35 --> M5[M5 Theorem A]
  M4 --> M5
  M5 --> M6[M6 Theorem B, Q]
  M0 --> M7a[M7.1-M7.7 stabilizer, normal, slicestab]
  M0 --> M7b[M7.8-M7.9 determinant]
  M7a --> M7c[M7.13-M7.16 invariants]
  M7b --> M7d[M7.10-M7.12 sing]
  M4 --> M7d
  M5 --> M7d
  M6 --> M8[M8 Luna part, L]
  M7a --> M8
  M7c --> M8
  M7d --> M8
```

| Milestone | Depends on | Axioms | Lines (estimate) | Risk | Status |
|---|---|---|---|---|---|
| M0 | – | – | 350 | low | done, except optional M0.8 |
| M1 | M0 (bridge only) | – | 60 exist, about 120 bridge | low | done |
| M2 | M0, M1 | HM | 450 | low–medium | done |
| M3 | M0, M1.4; M3.5 needs M2 | HM in M3.5 | 450 | low | done |
| M4 | M0, M3.2, M3.6–M3.8 | – | 600–900 | medium–high | done |
| M5 | M2, M3, M4 | HM | 300 | low | done |
| M6 | M5 | HM, Q | 300 | low | done, except optional M6.8 |
| M7 | M0; M7.3 uses M3.6; M7.10–M7.12 use M4, M5, M6.1 | HM in M7.11, M7.12 | 1200 | medium | done |
| M8 | M6, M7 | HM, Q, L | 2000–4000 (about 5750 written) | high | done, except optional M8.11 |

**Parallel work** (after M0 is frozen):
- Track 1: M1.4, then M3.1–M3.4.
- Track 2: M2.1–M2.3.
- Track 3: M4.1–M4.4 (pure power series, independent of cubics), then M4.5–M4.9 once M3.2 and M3.8 exist.
- Track 4: M7.3–M7.7 and M7.8–M7.9.
- Track 5: M7.13–M7.15 (pure algebra of six variables).
- M5 joins tracks 1–3; M6 follows; M8 comes last, beginning with the statement of M8.8 and the design of M8.3.

**Layout as planned.** The files as built are listed in `GITCubicSurfaces.lean`; some have other names than here:

```text
GITCubicSurfaces.lean                 -- imports the library
GITCubicSurfaces/
  Defs/Forms.lean                     -- §3.1
  Defs/Stability.lean                 -- §3.2
  Defs/Singularities.lean             -- §3.3, f₀, gitSetoid, Mbar, sliceForm
  Axioms.lean                         -- hilbert_mumford, mumford_quotient; imports Defs only
  Axioms/Luna.lean                    -- added at M8
  Orbit.lean                          -- M0.4, M0.5, M0.7
  Limits.lean                         -- M0.6
  Families/Weights.lean               -- M1.1-M1.3
  Families/NormalForms.lean           -- M1.4
  OnePS/Diagonal.lean                 -- M2.1, M2.2
  Combinatorial.lean                  -- M2.3-M2.5
  Forms/Binary.lean                   -- M3.1, M3.2
  Forms/Reduce.lean                   -- M3.3-M3.5
  Singular/Transport.lean             -- M3.6-M3.8
  PowerSeries/FixedPoint.lean         -- M4.1, M4.2
  PowerSeries/Coordinates.lean        -- M4.3, M4.4
  Singular/TypeA.lean                 -- M4.5-M4.9
  TheoremA.lean                       -- M5
  TheoremB.lean                       -- M6
  Slice/Defs.lean                     -- M7.1, M7.2
  Slice/Stabilizer.lean               -- M7.3, M7.4
  Slice/Stability.lean                -- M7.5-M7.7
  Slice/Singularities.lean            -- M7.8-M7.12
  Slice/Invariants.lean               -- M7.13-M7.16
  Luna/Chart.lean                     -- M8.2
  Luna/Model.lean                     -- M8.3
  Luna/Slice.lean                     -- M8.4-M8.8
  Luna/Smooth.lean                    -- M8.9, M8.10
  Targets/                            -- frozen statements still with sorry; imported by nothing
```

## 6. Verification policy

- **Allowed axioms:** `propext`, `Classical.choice`, `Quot.sound`, and the project axioms that Patricio has approved, each recorded with the date of approval beside its statement. No other `axiom`, no `native_decide`, no assumption bundles or hypotheses that stand in for unproved facts.
- **Per theorem:** run `#print axioms` and compare with the expected list. A theorem that depends on more than listed here is a failure even if every axiom is approved.

| Theorem | Project axioms expected |
|---|---|
| `thmA` | `hilbert_mumford` |
| `thmB_f₀_sing`, `thmC_stab`, `thmC_normal`, `slice_equivariant`, `thmC_slicestab`, `thmC_invariants`, `thmC_disc` | none |
| `thmB_orbit`, `thmB_boundary`, `thmB_fibre` | `hilbert_mumford`, `mumford_quotient` |
| `thmC_sing` | `hilbert_mumford` |
| `explicitslice`, `thmC_slice_ac`, `thmC_smooth`, `thmC_disc_smooth`, `thmC_disc_preimage` | all three |

- **Statement audit:** every definition in §3 and every target theorem is compared with the article by an agent that did not write it (skill `lean-statement-audit`), before proofs rely on it. A changed statement is audited again.
- **No `sorry` in finished modules.** Statements awaiting proof stay in `Targets/`, which no finished module imports.
- **Tau Ceti:** follow `.claude/skills/lean-tau-ceti/SKILL.md`, check the axioms of every imported declaration, and record the use here and in `journal.md`. It is pinned to tag v4.37.0 (`8da081f3`). `allowNonModules = true` in `lakefile.toml` silences a Lake warning that otherwise repeats without bound. In use, all with standard axioms only:

| Tau Ceti module | Declarations | Used in |
|---|---|---|
| `RingTheory.Kaehler.FormallyEtale` | `formallyEtale_of_bijective_mapBaseChange` | `Luna/EtaleAt` (M8.4) |
| `RingTheory.Smooth.Retract` | `Algebra.FormallySmooth.of_retract` | `Luna/ChartSmooth` (M8.2) |
| `RingTheory.Invariant.FiniteType` | finite generation of the invariants of a finite group (an instance, for $S_3$) | `Luna/PointsB` (M8.3) |
| `RingTheory.RegularLocalRing.Descent`, `.Basic` | `IsRegularLocalRing.of_flat_of_isLocalHom`, `.quotient_span_singleton`, `.span_singleton_isPrime_of_notMem_sq`, `.isDomain`, `IsRegularRing.of_isLocalization` | `Luna/LocalRings`, `Smooth`, `Disc` (M8.9, M8.10) |
| `RingTheory.KrullDimension.Fiber`, `.FiniteType` | `ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq`, `height_eq_ringKrullDim_of_isMaximal`, `ringKrullDim_localization_away` | the same |
| `RingTheory.Smooth.GeometricallyReduced` | `isReduced_quotient_map_of_smooth` | `Luna/Disc` (M8.10) |

- The drafts in `notes/lean-drafts/` import each other by bare file name and are not built by `lake build`; porting them into the library is part of M0.

## 7. Gaps found in the article

The research and the audit found **no false statement**. The following steps are unproved, uncited or unclear.

| Lines | Issue | Handled by |
|---|---|---|
| ll. 146, 170–178 | $\rho(t)\cdot f=g^{-1}\cdot(\lambda(t)\cdot(g\cdot f))$ needs a left action, while the formula at l. 146 suggests $f\circ g$ | §3.5 |
| l. 175 | Diagonalizability of one-parameter subgroups is stated without proof or citation | M2.1 |
| ll. 218–220 | That the Tjurina algebra depends only on the complete local ring is asserted | not needed (M4) |
| l. 406 | Non-emptiness of the stable locus needs a surface with at most $A_1$ points, which appears only at l. 411 | Cor. `dimension` not planned |
| ll. 407, 451, 629 | $\dim$ orbit $=\dim G-\dim$ stabilizer is used without citation | not needed |
| ll. 450–452 | Borel's result is avoidable | M6.4 |
| l. 420 vs l. 502 | $f_0$ changes from $xyw+z^3$ to $xyz+w^3$ | M6.1 |
| l. 583 | Smoothness and affineness of $\Gamma\times^HW_1$ are asserted | M8.3 |
| ll. 597–600 | "Saturated affine open, so $\pi^{-1}(U)$ with $U$ affine" is used without comment (it is true) | M8.8 |
| ll. 632–633 | A second, uncited use of Borel's result | M7.5 |
| l. 671 vs l. 718; l. 162 vs l. 200; l. 659 vs l. 771 | Notation clashes: $A_1,B_1$ against type $A_1$ and the invariants $A,B$; $\rho$ for a subgroup and a series; $D$ against $\mathcal D$ | Lean names differ |
| ll. 803–805 | Uses Luna's full slice theorem, a further cited input | out of scope |

## 8. What was checked, and by whom

- The research and the audit compiled the drafts; the audit reproduced the research's checks. The only `sorry`s are in the target statement files and one in `Poly.lean`.
- MFK, Borel, Luna and Drézet were not opened; theorem numbers there are the article's.
- Tau Ceti declarations other than two were read in the source and not elaborated.
- Three arguments in this blueprint are new, and were not seen by the audit: M7.9, the outline of M8.10, and the choice of $\theta_1$ in M8.3. The orchestrating agent checked them on paper after the blueprint was written.
- After the blueprint was written, the draft files were recompiled from `notes/lean-drafts/` (all except `README.md`); they compile, with `sorry` only where stated above.
- The variant of the degeneration in M6.1 and the proofs of M7.3 and M7.12 spell out short steps and are also uncompiled.

- M8 was written after the audit. `thmC_slice_ac`, `thmC_smooth`, `thmC_disc_smooth` and the definitions in `Defs/Chart.lean` have the audited wording. `explicitslice` and `thmC_disc_preimage` are new statements. An independent agent then compared them with the article (`notes/m8-statement-audit.md`): faithful with caveats, no finding above low severity. Facts that the audit found implied but not stated are now theorems in `Luna/Consequences.lean`: `chart_iff_git`, `explicitslice_base`, `thmC_disc_image`.

## 9. Open points and decisions waiting for Patricio

**Decisions.**
1. Done 2026-12-21: the inputs are carried as named axioms.
2. Done 2026-12-21: `hilbert_mumford` and `mumford_quotient` approved as stated in §2.1 and §2.2.
3. As built: no Borel axiom, because it is not needed. Patricio has not commented on this.
4. Done 2026-12-21: `luna_fundamental_lemma` approved as stated in §2.3.
5. Decided 2026-12-21: the article's final proposition on stable points (ll. 795–806) is left out, and so are the other parts listed as not formalized.
6. As built: Theorem B uses the set-level $\overline M$; the optional `Proj` bridge (M6.8) was not done. Patricio has not commented on this.

**Open mathematical and formalization points.**
1. **$H$-invariant $\theta$ (M7.9).** The research's argument gives an $H$-stable open set but not the invariant polynomial that the audit's target requires. The repair given in M7.9 is now proved in Lean (`exists_theta`).
2. **Discriminant locus (M8.10).** Proved near $o$. The article also claims that $\mathcal D$ is closed in all of $\overline M$; this is not stated in Lean, and it uses a part of the quotient theorem that is not assumed.
3. Done: **`explicitslice`(b)** is stated and proved.
4. Done: **$\Gamma\times^HZ$** and the étaleness criterion.
5. **Not stated in Lean:** $\pi(F_{u,v})=o$ for the non-stable points of the slice (M7.12); $H$-stability in Lemma `normal` and the identification with the normal space; the abstract isomorphism $H\cong\mathbb G_m^2\rtimes S_3$.
6. **Interpretation:** type $A_n$ is formalized through a $k$-algebra isomorphism of power series quotients in some chart (§3.3); the comparison with the completed stalk of the scheme is not proved. `ClosedOrbit` is formalized through homogeneous polynomials (M0.8).
7. **`Mbar` near $o$** appears in two models: classes of `GITEquiv` (M6) and `chartRing` (M8). Two forms of the chart have the same values on `chartRing` exactly when they are `GITEquiv` (`chart_iff_git`). `Mbar` as a projective variety is not built.
8. **Not formalized, by plan:** Corollary `dimension` (ll. 400–408), the examples (ll. 410–416) and the final proposition on stable points (ll. 795–806).
