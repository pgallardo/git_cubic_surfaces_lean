import Ax
open MvPolynomial CubicGIT Matrix
open scoped MatrixGroups
universe u
variable {k : Type u} [Field k]
-- degenerate cases of the definitions
example : ¬ Semistable (0 : CubicForm k) := by
  rintro ⟨d, P, hd, hP, -, h⟩
  apply h
  have := hP.eval_smul (0:k) (0 : Mon3 → k)
  have e : (fun m : Mon3 => (0 : CubicForm k).1.coeff m.1) = 0 := by funext m; simp
  rw [evalAt, e]; simpa [zero_pow hd.ne'] using this
/-- trivial 1-PS -/
def triv : OnePS k := ⟨1, fun i j => ⟨0, Polynomial.C ((1 : Matrix (Fin 4) (Fin 4) k) i j), fun t => by simp⟩⟩
-- the trivial 1-PS never satisfies the non-triviality clause and never gives limit 0 of f ≠ 0
example : ¬ ∃ t, (triv (k := k)).toHom t ≠ 1 := by rintro ⟨t, h⟩; exact h rfl
example [Infinite k] (f : CubicForm k) (hf : f ≠ 0) : ¬ HasLimit triv f 0 := by
  rintro ⟨F, h1, h2⟩
  apply hf; apply Subtype.ext; ext a
  by_cases ha : a.degree = 3
  · have h : ∀ t : kˣ, (F ⟨a, ha⟩).eval (t:k) = f.1.coeff a := fun t => by
      rw [← h1 t ⟨a, ha⟩]; change ((1 : SL(4,k)) • f).1.coeff a = _; rw [one_smul]
    have : F ⟨a, ha⟩ = Polynomial.C (f.1.coeff a) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.Infinite.mono (s := {x | x ≠ 0}) (fun x hx => ?_) (Set.finite_singleton (0:k)).infinite_compl
      simpa using h (Units.mk0 x hx)
    have h0 := h2 ⟨a, ha⟩
    rw [this] at h0; simpa using h0.symm
  · rw [f.2.coeff_eq_zero ha]; simp
