import CTargets
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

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
end CubicGIT
