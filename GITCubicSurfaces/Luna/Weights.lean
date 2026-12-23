import GITCubicSurfaces.Luna.Model

/-!
# The coordinate ring of `Y` is finitely generated, and its points

Blueprint M8.3. The group `𝐇` is a torus of rank 3 extended by `S₃`. Invariants of the torus are spanned
by monomials of trivial weight. The projection to them is a polynomial in one torus element.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-! ### The matrices `hMat` -/

lemma hMat_mul (σ τ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) :
    hMat σ 1 * hMat τ a = hMat (σ * τ) a := by
  ext i j
  rw [Matrix.mul_apply]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change ∑ l, hMat σ 1 i l * hMat τ a l 3 = hMat (σ * τ) a i 3
    simp only [hMat_last, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [hMat_cast, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Pi.one_apply, ite_mul, one_mul, zero_mul]
    rfl

lemma hMat_one : hMat (1 : Equiv.Perm (Fin 3)) (1 : Fin 3 → k) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change hMat 1 1 i 3 = _
    rw [hMat_last, Matrix.one_apply]; rfl
  · rw [hMat_cast, Matrix.one_apply]; rfl

lemma mul_hMat_one_cast (g : Matrix (Fin 4) (Fin 4) k) (d : k) (a : Fin 3 → k) (i : Fin 4) (j : Fin 3) :
    (g * (d • hMat 1 a)) i j.castSucc = d * a j * g i j.castSucc := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
  · rw [Matrix.smul_apply, hMat_cast, Equiv.Perm.one_apply, ite_eq_left rfl, smul_eq_mul]; ring
  · intro l _ hl
    rw [Matrix.smul_apply, hMat_cast, Equiv.Perm.one_apply, ite_eq_right hl, smul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_hMat_one_last (g : Matrix (Fin 4) (Fin 4) k) (d : k) (a : Fin 3 → k) (i : Fin 4) :
    (g * (d • hMat 1 a)) i 3 = d * g i 3 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.smul_apply, hMat_last, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

lemma det_hMat_one (d : k) (a : Fin 3 → k) (ha : ∏ i, a i = 1) : (d • hMat 1 a).det = d ^ 4 := by
  have : hMat (1 : Equiv.Perm (Fin 3)) a = Matrix.diagonal ![a 0, a 1, a 2, 1] := by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change hMat 1 a i 3 = _
      rw [hMat_last]; fin_cases i <;> simp [Matrix.diagonal]
    · rw [hMat_cast]; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [Matrix.det_smul, this, Matrix.det_diagonal, Fin.prod_univ_four, Fintype.card_fin]
  rw [Fin.prod_univ_three] at ha
  simp [ha]

/-! ### The torus -/

variable (k) in
/-- `Y` over all of `W`. -/
abbrev Y1 : Type u := Yp (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k)

variable (k) in
/-- Elements `d · diag(a, 1)` of the torus. -/
abbrev Tor : Type u := {t : k × (Fin 3 → k) // t.1 ≠ 0 ∧ ∏ i, t.2 i = 1}

lemma Tor.ne (t : Tor k) (i : Fin 3) : t.1.2 i ≠ 0 := fun h => by
  have := t.2.2; rw [Finset.prod_eq_zero (Finset.mem_univ i) h] at this; exact zero_ne_one this

/-- The torus acts on `Y` on the right. -/
noncomputable def rt (t : Tor k) (p : Y1 k) : Y1 k :=
  ⟨(p.1.1 * (t.1.1 • hMat 1 t.1.2), tact (t.1.2)⁻¹ p.1.2), by
    rw [Matrix.det_mul, det_hMat_one _ _ t.2.2]
    exact mul_ne_zero p.2.1 (pow_ne_zero _ t.2.1), by simp⟩

lemma tact_inv {a : Fin 3 → k} (ha : ∀ i, a i ≠ 0) (s : Fin 3 ⊕ Fin 3 → k) : tact a (tact a⁻¹ s) = s := by
  funext x
  rcases x with i | i
  · change a i ^ 3 * ((a i)⁻¹ ^ 3 * s _) = _
    rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ (ha i))]
  · change a i ^ 2 * ((a i)⁻¹ ^ 2 * s _) = _
    rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ (ha i))]

lemma rel_rt (t : Tor k) (p : Y1 k) : Rel (rt t p).1 p.1 :=
  ⟨t.1.1, 1, t.1.2, t.2.1, t.2.2, rfl, by
    rw [← tact_eq_sliceAct]; exact (tact_inv t.ne _).symm⟩

/-- Weights: a power of `d` and powers of `a_i`. -/
abbrev Wt := ℤ × (Fin 3 → ℤ)

/-- The character of a weight. -/
def ch (χ : Wt) (t : Tor k) : k := t.1.1 ^ χ.1 * ∏ i, t.1.2 i ^ χ.2 i

lemma ch_add (χ ψ : Wt) (t : Tor k) : ch (χ + ψ) t = ch χ t * ch ψ t := by
  simp only [ch, Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add₀ t.2.1]
  simp_rw [zpow_add₀ (t.ne _), Finset.prod_mul_distrib]; ring

lemma ch_zero (t : Tor k) : ch 0 t = 1 := by simp [ch]

lemma ch_ne (χ : Wt) (t : Tor k) : ch χ t ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ t.2.1) (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (t.ne i))

/-- Coordinates on `Y`, and `1 / det`. -/
noncomputable def zc : Option Idx → Y1 k → k
  | none => fun p => (p.1.1.det)⁻¹
  | some i => fun p => cY _ p i

/-- Their weights. -/
def wtc : Option Idx → Wt
  | none => (-4, 0)
  | some (.inl (_, j)) => (1, Fin.lastCases (motive := fun _ => Fin 3 → ℤ) 0 (fun j => Pi.single j 1) j)
  | some (.inr (.inl i)) => (0, Pi.single i (-3))
  | some (.inr (.inr i)) => (0, Pi.single i (-2))

lemma ch_single (e : ℤ) (i : Fin 3) (n : ℤ) (t : Tor k) :
    ch (e, Pi.single i n) t = t.1.1 ^ e * t.1.2 i ^ n := by
  unfold ch
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma zc_rt (i : Option Idx) (t : Tor k) (p : Y1 k) : zc i (rt t p) = ch (wtc i) t * zc i p := by
  rcases i with _ | ⟨i, j⟩ | i | i
  · change ((p.1.1 * (t.1.1 • hMat 1 t.1.2)).det)⁻¹ = ch (-4, 0) t * (p.1.1.det)⁻¹
    rw [Matrix.det_mul, det_hMat_one _ _ t.2.2, mul_inv, mul_comm]
    congr 1
    change _ = t.1.1 ^ (-4 : ℤ) * ∏ i, t.1.2 i ^ (0 : ℤ)
    simp only [zpow_zero, Finset.prod_const_one, mul_one, _root_.zpow_neg]
    norm_cast
  · change (p.1.1 * (t.1.1 • hMat 1 t.1.2)) i j = ch (wtc (some (.inl (i, j)))) t * p.1.1 i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change (p.1.1 * (t.1.1 • hMat 1 t.1.2)) i 3 = _ * p.1.1 i 3
      rw [mul_hMat_one_last]
      have : wtc (some (.inl (i, Fin.last 3))) = (1, 0) := by
        simp only [wtc, Fin.lastCases_last]
      rw [this]; simp [ch]
    · rw [mul_hMat_one_cast]
      have : wtc (some (.inl (i, j.castSucc))) = (1, Pi.single j 1) := by simp [wtc]
      rw [this, ch_single]; simp
  · change (t.1.2 i)⁻¹ ^ 3 * p.1.2 (.inl i) = ch (0, Pi.single i (-3)) t * p.1.2 (.inl i)
    rw [ch_single, zpow_zero, one_mul, _root_.zpow_neg, inv_pow]; norm_cast
  · change (t.1.2 i)⁻¹ ^ 2 * p.1.2 (.inr i) = ch (0, Pi.single i (-2)) t * p.1.2 (.inr i)
    rw [ch_single, zpow_zero, one_mul, _root_.zpow_neg, inv_pow]; norm_cast

lemma zc_mem (i : Option Idx) : zc i ∈ ringC (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k) := by
  rcases i with _ | ⟨i, j⟩ | i
  · exact detInv_mem
  · exact entry_mem i j
  · exact coord_mem i

/-- Every function on `Y1` is a polynomial in the `zc i`. -/
lemma exists_zpoly {F : Y1 k → k} (hF : F ∈ ringC (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k)) :
    ∃ P : MvPolynomial (Option Idx) k, ∀ p, F p = eval (fun i => zc i p) P := by
  obtain ⟨n, P, hP⟩ := hF
  refine ⟨rename some P * X none ^ n, fun p => ?_⟩
  have h := hP p
  rw [eval_qY_pt, map_one, mul_one] at h
  rw [map_mul, eval_rename, map_pow, eval_X]
  change F p = eval (cY _ p) P * ((p.1.1.det)⁻¹) ^ n
  rw [← h, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ p.2.1)]

/-- Monomials in the `zc i`. -/
noncomputable def mon (m : Option Idx → ℕ) : Y1 k → k := ∏ i, zc i ^ m i

/-- The weight of a monomial. -/
def wtm : (Option Idx → ℕ) →+ Wt where
  toFun m := ∑ i, m i • wtc i
  map_zero' := by simp
  map_add' m n := by simp [add_smul, Finset.sum_add_distrib]

lemma mon_rt (m : Option Idx → ℕ) (t : Tor k) (p : Y1 k) : mon m (rt t p) = ch (wtm m) t * mon m p := by
  have h1 : ∀ (s : Finset (Option Idx)), ch (∑ i ∈ s, m i • wtc i) t = ∏ i ∈ s, ch (wtc i) t ^ m i := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ch_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ch_add, ih]
      congr 1
      induction m a with
      | zero => simp [ch_zero]
      | succ n hn => rw [succ_nsmul, ch_add, hn, pow_succ]
  change _ = ch (∑ i, m i • wtc i) t * _
  rw [h1, mon, Finset.prod_apply, Finset.prod_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.pow_apply, Pi.pow_apply, zc_rt, mul_pow]

lemma mon_mem (m : Option Idx → ℕ) : mon m ∈ ringC (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k) :=
  Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (zc_mem i) _

/-- Monomials of trivial weight. -/
def trivWt : Wt →+ ℤ × ℤ × ℤ where
  toFun χ := (χ.1, χ.2 0 - χ.2 2, χ.2 1 - χ.2 2)
  map_zero' := by simp
  map_add' a b := by simp; constructor <;> ring

lemma ch_of_triv {χ : Wt} (h : trivWt χ = 0) (t : Tor k) : ch χ t = 1 := by
  simp only [trivWt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero] at h
  obtain ⟨h0, h1, h2⟩ := h
  have e : χ.2 = fun _ => χ.2 2 := by
    funext i; fin_cases i
    · exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp h2
    · rfl
  rw [ch, h0, e, zpow_zero, one_mul, Finset.prod_zpow, t.2.2, _root_.one_zpow]

variable (k) in
/-- A torus element on which only trivial weights are trivial. -/
def τ₀ [CharZero k] : Tor k := ⟨(2, ![3, 5, 15⁻¹]), two_ne_zero, by
  rw [Fin.prod_univ_three]; simp; norm_num⟩

lemma triv_of_ch [CharZero k] {χ : Wt} (h : ch χ (τ₀ k) = 1) : trivWt χ = 0 := by
  have h1 : ((2 : ℚ) ^ χ.1 * (3 ^ (χ.2 0 - χ.2 2) * 5 ^ (χ.2 1 - χ.2 2))) = 1 := by
    have : (((2 : ℚ) ^ χ.1 * (3 ^ (χ.2 0 - χ.2 2) * 5 ^ (χ.2 1 - χ.2 2)) : ℚ) : k) = 1 := by
      rw [← h, ch, Fin.prod_univ_three]
      push_cast
      change _ = (2 : k) ^ χ.1 * (3 ^ χ.2 0 * 5 ^ χ.2 1 * (15⁻¹) ^ χ.2 2)
      rw [show (15 : k) = 3 * 5 by norm_num, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), _root_.inv_zpow, mul_zpow]
      field_simp
    exact_mod_cast this
  have v : ∀ (p : ℕ) [Fact p.Prime], padicValRat p ((2 : ℚ) ^ χ.1 * (3 ^ (χ.2 0 - χ.2 2) * 5 ^ (χ.2 1 - χ.2 2)))
      = χ.1 * padicValRat p 2 + ((χ.2 0 - χ.2 2) * padicValRat p 3 + (χ.2 1 - χ.2 2) * padicValRat p 5) := by
    intro p _
    have hz : ∀ (q : ℚ), q ≠ 0 → ∀ n : ℤ, padicValRat p (q ^ n) = n * padicValRat p q := by
      intro q hq n
      exact padicValRat.zpow q
    rw [padicValRat.mul (by positivity) (by positivity), padicValRat.mul (by positivity) (by positivity),
      hz _ (by norm_num), hz _ (by norm_num), hz _ (by norm_num)]
  have pv : ∀ p q : ℕ, [Fact p.Prime] → [Fact q.Prime] → padicValRat p (q : ℚ) = if p = q then 1 else 0 := by
    intro p q hp hq
    rw [padicValRat.of_nat]
    split_ifs with e
    · subst e; simp
    · rw [padicValNat_primes e]; rfl
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have a2 := v 2
  have a3 := v 3
  have a5 := v 5
  rw [h1, padicValRat.one] at a2 a3 a5
  have b22 := pv 2 2; have b23 := pv 2 3; have b25 := pv 2 5
  have b32 := pv 3 2; have b33 := pv 3 3; have b35 := pv 3 5
  have b52 := pv 5 2; have b53 := pv 5 3; have b55 := pv 5 5
  norm_num at b22 b23 b25 b32 b33 b35 b52 b53 b55
  simp only [b22, b23, b25] at a2
  simp only [b32, b33, b35] at a3
  simp only [b52, b53, b55] at a5
  simp only [trivWt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero]
  refine ⟨by linarith, by linarith, by linarith⟩

end CubicGIT
