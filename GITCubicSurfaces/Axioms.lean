import GITCubicSurfaces.Defs.Stability

/-!
# Assumed inputs

The two results of geometric invariant theory that this project assumes. Patricio approved both
exact statements on 2026-12-21. No other axiom may be added without the same approval.

`#print axioms` lists them by name under every theorem that uses them.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- **Hilbert–Mumford criterion** (MFK, Thm. 2.1; article Thm. `hm`), hard directions only. The
converses are proved in `GITCubicSurfaces.Limits`. Approved by Patricio on 2026-12-21. -/
axiom hilbert_mumford (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (f : CubicForm k) (hf : f ≠ 0) :
    (¬ Semistable f → ∃ ρ : OnePS k, HasLimit ρ f 0) ∧
    (¬ Stable f → ∃ ρ : OnePS k, (∃ t, ρ.toHom t ≠ 1) ∧ ∃ h, HasLimit ρ f h)

/-- **Mumford's quotient theorem** (MFK, Thm. 1.10 (c), (d); article Thm. `quotient`): every fibre of
`π : ℙ V^ss → Mbar` contains a closed orbit, and the stable locus is saturated. Two forms lie in the
same fibre when the same homogeneous invariants vanish on them (`GITEquiv`), which describes the
points of `Mbar = Proj k[V]^G`. Approved by Patricio on 2026-12-21. -/
axiom mumford_quotient (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ f : CubicForm k, Semistable f → ∃ q, Polystable q ∧ GITEquiv f q) ∧
    (∀ f h : CubicForm k, Stable f → Semistable h → GITEquiv f h → Stable h)

end CubicGIT
