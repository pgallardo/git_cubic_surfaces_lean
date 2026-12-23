import Mathlib
-- (1) exact factorisation behind the simplified splitting lemma
example {R : Type*} [CommRing R] (X Y a b r h : R) (H : h = X*b + Y*a + a*b + r) :
    X*Y + h = (X+a)*(Y+b) + r := by subst H; ring
-- (2) article Prop 5.10 key implication
example {k : Type*} [Field k] (x y z A B : k) (hx : x ≠ 0) (h1 : x*z + y*A = 0) (h2 : x*y + z*B = 0)
    (h : x^2 ≠ A*B) : y = 0 ∧ z = 0 := by
  have hy : y * (x^2 - A*B) = 0 := by linear_combination x*h2 - B*h1
  have y0 : y = 0 := (mul_eq_zero.mp hy).resolve_right (sub_ne_zero.mpr h)
  subst y0; exact ⟨rfl, by simpa [hx] using h1⟩
-- (3) discriminant: multiple root iff 4v^3+27u^2 = 0
example {k : Type*} [Field k] [CharZero k] (u v t : k) (h1 : t^3+v*t+u = 0) (h2 : 3*t^2+v = 0) :
    4*v^3+27*u^2 = 0 := by
  have hv : v = -3*t^2 := by linear_combination h2
  have hu : u = 2*t^3 := by linear_combination h1 - t*h2 + 0*hv
  subst hv; subst hu; ring
-- (4) root of units in k[[X,Y,Z]]
example {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) (hn : 0 < n)
    (u : MvPowerSeries (Fin 3) k) (hu : MvPowerSeries.constantCoeff u ≠ 0) : ∃ v, v ^ n = u := by
  classical
  let I : Ideal (MvPowerSeries (Fin 3) k) := Ideal.span (Set.range MvPowerSeries.X)
  have hmem : ∀ f : MvPowerSeries (Fin 3) k, MvPowerSeries.constantCoeff f = 0 → f ∈ I := by
    sorry
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (MvPowerSeries.constantCoeff u) hn
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hc; exact hu hc.symm
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (I := I) (Polynomial.X ^ n - Polynomial.C u)
    (Polynomial.monic_X_pow_sub_C u hn.ne') (MvPowerSeries.C c)
    (by apply hmem; simp [hc])
    (by
      have : IsUnit (Polynomial.eval (MvPowerSeries.C (σ := Fin 3) c)
          (Polynomial.derivative (Polynomial.X ^ n - Polynomial.C u))) := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff]
        simp [Polynomial.derivative_X_pow, hc0, hn.ne']
      exact this.map _)
  exact ⟨a, by simpa [Polynomial.IsRoot, sub_eq_zero] using ha⟩
