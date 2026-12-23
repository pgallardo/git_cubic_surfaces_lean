import GITCubicSurfaces.Axioms
import GITCubicSurfaces.Orbit

/-!
# The orbit of `f₀` is closed, without Borel's theorem

Blueprint item M6.4. Uses the axiom `mumford_quotient`.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- **Borel is not needed.** If every strictly semistable form degenerates to `f₀` (article Prop.
`degenerate`) then the orbit of `f₀` is closed, using only the quotient theorem. -/
theorem closedOrbit_of_degenerate [IsAlgClosed k] [CharZero k] (f₀ : CubicForm k)
    (hss : Semistable f₀) (hns : ¬ Stable f₀)
    (hdeg : ∀ f : CubicForm k, Semistable f → ¬ Stable f → InOrbitClosure f f₀) :
    ClosedOrbit f₀ := by
  obtain ⟨hclosed, hsat⟩ := mumford_quotient k
  obtain ⟨q, ⟨hq, hqc⟩, he⟩ := hclosed f₀ hss
  have hqs : ¬ Stable q := fun h => hns (hsat q f₀ h hss fun d P h1 h2 => (he d P h1 h2).symm)
  exact hqc.of_sameOrbit (hqc f₀ hss (hdeg q hq hqs))

end CubicGIT
