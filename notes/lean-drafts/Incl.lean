import Mathlib
-- "None contains another" witnesses for Props maxN, maxU
def m : List (ℕ×ℕ×ℕ×ℕ) := [(1,0,1,1),(0,2,0,1),(1,0,0,2),(0,0,3,0)]
def N1 (a b c d : ℕ) : Bool := d ≤ a
def N2 (a b c d : ℕ) : Bool := 2*d ≤ a+b
def N3 (a b c d : ℕ) : Bool := c+d ≤ 2*a
def U1 (a b c d : ℕ) : Bool := b+c+d < 3*a
def U2 (a b c d : ℕ) : Bool := 5*d < 3*a+b+c
def U3 (a b c d : ℕ) : Bool := c+5*d < 3*a+3*b
example : N1 1 0 1 1 ∧ ¬N2 1 0 1 1 ∧ N2 0 2 0 1 ∧ ¬N1 0 2 0 1 ∧ N3 1 0 0 2 ∧ ¬N1 1 0 0 2 ∧ ¬N2 1 0 0 2 ∧ N1 0 0 3 0 ∧ N2 0 0 3 0 ∧ ¬N3 0 0 3 0 := by decide
example : U1 1 0 0 2 ∧ ¬U2 1 0 0 2 ∧ ¬U3 1 0 0 2 ∧ U2 0 0 3 0 ∧ ¬U1 0 0 3 0 ∧ ¬U3 0 0 3 0 ∧ U3 0 2 0 1 ∧ ¬U1 0 2 0 1 ∧ ¬U2 0 2 0 1 := by decide
