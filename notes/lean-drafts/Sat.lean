import Defs
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

/-- MFK Thm 1.10 (d) only: the stable locus is saturated. -/
axiom mumford_saturation (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (f h : CubicForm k) : Stable f → Semistable h → GITEquiv f h → Stable h

/-- Same point of `Proj k[V]^G` along orbit closures (no limit needed). -/
theorem GITEquiv.of_inOrbitClosure {f h : CubicForm k} (hh : Semistable h)
    (hc : InOrbitClosure f h) : GITEquiv f h := by
  obtain ⟨e, Q, he, hQ, hQi, hQh⟩ := hh
  intro d P hP hPi
  refine ⟨fun h0 => hc d P hP fun g => by rw [hPi g f, h0], fun h0 => ?_⟩
  by_contra hne
  have key := hc (d * e) (C (evalAt Q f ^ d) * P ^ e - C (evalAt P f ^ e) * Q ^ d)
    (((hP.pow e).C_mul _).sub (by simpa [mul_comm] using (hQ.pow d).C_mul (evalAt P f ^ e)))
    (fun g => by
      have h1 := hPi g f; have h2 := hQi g f
      simp only [evalAt, map_sub, map_mul, map_pow, eval_C] at h1 h2 ⊢
      rw [h1, h2]; ring)
  simp only [evalAt, map_sub, map_mul, map_pow, eval_C] at key h0 hQh hne
  rw [h0, zero_pow he.ne', mul_zero, zero_sub, neg_eq_zero] at key
  exact mul_ne_zero (pow_ne_zero e hne) (pow_ne_zero d hQh) key

/-- The existence clause of the quotient axiom is not needed: saturation plus a statement about
strictly semistable `h` that is finite linear algebra (`rank gl₄·h ≤ 14` forces `h ~ f₀`). -/
theorem closedOrbit_of_rank [IsAlgClosed k] [CharZero k] (f₀ : CubicForm k)
    (hss : Semistable f₀) (hns : ¬ Stable f₀)
    (hrank : ∀ h : CubicForm k, Semistable h → ¬ Stable h → InOrbitClosure f₀ h → SameOrbit f₀ h) :
    ClosedOrbit f₀ := by
  intro h hs hc
  refine hrank h hs (fun hst => hns ?_) hc
  exact mumford_saturation k h f₀ hst hss
    fun d P a b => ((GITEquiv.of_inOrbitClosure hs hc) d P a b).symm
end CubicGIT
#print axioms CubicGIT.GITEquiv.of_inOrbitClosure
#print axioms CubicGIT.closedOrbit_of_rank
