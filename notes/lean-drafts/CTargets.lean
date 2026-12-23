import Targets
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

/-! ### Theorem B, completed -/

/-- `f₀` has exactly the three singular points `e₁,e₂,e₃`, all of type `A₂`. -/
theorem thmB_f₀_sing [IsAlgClosed k] [CharZero k] :
    (∀ p : Fin 4 → k, SingularAt (f₀ : CubicForm k) p ↔
      ∃ (i : Fin 3) (c : k), c ≠ 0 ∧ p = c • Pi.single i.castSucc 1) ∧
    ∀ p : Fin 4 → k, SingularAt (f₀ : CubicForm k) p → IsTypeA 2 (f₀ : CubicForm k) p := sorry

/-- The fibre over `o`, with semistability a conclusion and not a hypothesis. -/
theorem thmB_fibre [IsAlgClosed k] [CharZero k] (h₀ : Semistable (f₀ : CubicForm k))
    (f : CubicForm k) (hf : f ≠ 0) :
    (∃ hs : Semistable f, Quotient.mk (gitSetoid k) ⟨f, hs⟩ = Quotient.mk (gitSetoid k) ⟨f₀, h₀⟩) ↔
      (∀ p, SingularAt f p → IsTypeA 1 f p ∨ IsTypeA 2 f p) ∧ ∃ p, SingularAt f p ∧ IsTypeA 2 f p :=
  sorry

/-! ### Theorem C, elementary part -/

/-- `x_j ↦ a_j x_{σ j}` for `j < 3`, `w ↦ w`. -/
def hMat (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => k) (if i = Fin.last 3 then 1 else 0)
    (fun j' => if i = (σ j').castSucc then a j' else 0) j

/-- Lemma `stab`: the stabilizer of `[f₀]` in `PGL₄` is `T ⋊ S₃`. -/
theorem thmC_stab [IsAlgClosed k] [CharZero k] (g : Matrix (Fin 4) (Fin 4) k) (hg : IsUnit g.det) :
    (∃ c : k, c ≠ 0 ∧ subst g (f₀ : CubicForm k).1 = C c * (f₀ : CubicForm k).1) ↔
      ∃ (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), d ≠ 0 ∧ ∏ i, a i = 1 ∧
        g = d • hMat σ a := sorry

/-- Lemma `normal`: `V = gl₄·f₀ ⊕ W`. -/
theorem thmC_normal [CharZero k] :
    let T := Submodule.span k (Set.range fun ij : Fin 4 × Fin 4 =>
      (X ij.1 * pderiv ij.2 (f₀ : CubicForm k).1 : MvPolynomial (Fin 4) k))
    let W := Submodule.span k (Set.range fun s : Fin 3 ⊕ Fin 3 => (Sum.elim
      (fun i => X i.castSucc ^ 3) (fun i => X i.castSucc ^ 2 * X 3) s : MvPolynomial (Fin 4) k))
    Disjoint T W ∧ T ⊔ W = homogeneousSubmodule (Fin 4) k 3 := sorry

/-- The action of `hMat σ a` on `W = k⁶`. -/
def sliceAct (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s : Fin 3 ⊕ Fin 3 → k) : Fin 3 ⊕ Fin 3 → k :=
  Sum.elim (fun i => a (σ.symm i) ^ 3 * s (.inl (σ.symm i)))
    (fun i => a (σ.symm i) ^ 2 * s (.inr (σ.symm i)))

/-- Polynomials on `W` invariant under `H = T ⋊ S₃`. -/
def HInvariant (P : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), ∏ i, a i = 1 →
    ∀ s, eval (sliceAct σ a s) P = eval s P

/-- `s : W → V` is `H`-equivariant. -/
theorem slice_equivariant (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1)
    (s : Fin 3 ⊕ Fin 3 → k) :
    subst (hMat σ a) (sliceForm (fun i => s (.inl i)) (fun i => s (.inr i))).1 =
      (sliceForm (fun i => sliceAct σ a s (.inl i)) (fun i => sliceAct σ a s (.inr i))).1 := sorry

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

section Inv
variable (k)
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

/-- Discriminant identity: actually proved. -/
theorem thmC_disc : ∏ i : Fin 3, (4 * X (.inr i) ^ 3 + 27 * X (.inl i) ^ 2) =
    64 * invGen k 0 ^ 3 + 432 * invGen k 2 + 2916 * invGen k 3 + 19683 * invGen k 1 ^ 2 := by
  simp [invGen, Fin.prod_univ_three]; ring
end Inv

/-! ### Theorem C, smoothness (needs Luna). `Mbar` near `o` as an affine chart `D₊(I)`. -/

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

/-- `Mbar` is smooth of dimension 4 at `o` (regular local ring; `k` is algebraically closed). -/
theorem thmC_smooth [IsAlgClosed k] [CharZero k] (d : ℕ) (hd : 0 < d) (I : MvPolynomial Mon3 k)
    (hI : I.IsHomogeneous d) (hinv : IsInvariant I) (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    IsRegularLocalRing (LocalRingAt d I f₀ h) ∧ ringKrullDim (LocalRingAt d I f₀ h) = 4 := sorry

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
end CubicGIT
#print axioms CubicGIT.thmC_disc
