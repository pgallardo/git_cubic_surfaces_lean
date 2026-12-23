import Mathlib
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
#print axioms maxN
#print axioms maxU
