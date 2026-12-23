import Ax
open MvPolynomial Matrix
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k]

lemma smul_smul_form (g : SL(4, k)) (c : k) (f : CubicForm k) : g • (c • f) = c • (g • f) :=
  Subtype.ext (by simp [smul_val])

lemma evalAt_smul {d : ℕ} {P : MvPolynomial Mon3 k} (hP : P.IsHomogeneous d) (c : k)
    (f : CubicForm k) : evalAt P (c • f) = c ^ d * evalAt P f := by
  have h := hP.eval_smul c (fun m : Mon3 => f.1.coeff m.1)
  have e : (fun m : Mon3 => (c • f).1.coeff m.1) = c • fun m : Mon3 => f.1.coeff m.1 := by
    funext m; simp
  rw [evalAt, e, h]; rfl

lemma SameOrbit.symm {f h : CubicForm k} (H : SameOrbit f h) : SameOrbit h f := by
  obtain ⟨g, c, rfl⟩ := H
  refine ⟨g⁻¹, c⁻¹, ?_⟩
  change f = ((c⁻¹ : kˣ) : k) • g⁻¹ • ((c : k) • g • f)
  rw [smul_smul_form, inv_smul_smul, smul_smul]; simp

lemma SameOrbit.trans {f h q : CubicForm k} (H : SameOrbit f h) (H' : SameOrbit h q) :
    SameOrbit f q := by
  obtain ⟨g, c, rfl⟩ := H
  obtain ⟨g', c', rfl⟩ := H'
  refine ⟨g' * g, c' * c, ?_⟩
  change (c' : k) • g' • ((c : k) • g • f) = ((c' * c : kˣ) : k) • (g' * g) • f
  rw [smul_smul_form, smul_smul, Units.val_mul, ← mul_smul g' g f]

/-- closure of an orbit only depends on the orbit -/
lemma InOrbitClosure.of_sameOrbit {f f' h : CubicForm k} (H : SameOrbit f f')
    (hc : InOrbitClosure f h) : InOrbitClosure f' h := by
  intro d P hP hv
  refine hc d P hP fun g => ?_
  obtain ⟨g₀, c, rfl⟩ := H
  have := hv (g * g₀⁻¹)
  change evalAt P ((g * g₀⁻¹) • ((c : k) • g₀ • f)) = 0 at this
  rw [smul_smul_form, ← mul_smul, inv_mul_cancel_right, evalAt_smul hP] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ c.ne_zero)

lemma ClosedOrbit.of_sameOrbit {f f' : CubicForm k} (H : SameOrbit f f') (hc : ClosedOrbit f) :
    ClosedOrbit f' := fun h hs hcl => H.symm.trans (hc h hs (hcl.of_sameOrbit H.symm))

/-- **Borel is not needed.** If every strictly semistable form degenerates to `f₀` (article Prop.
4.1) then the orbit of `f₀` is closed, using only the quotient theorem. -/
theorem closedOrbit_of_degenerate [IsAlgClosed k] [CharZero k] (f₀ : CubicForm k)
    (hss : Semistable f₀) (hns : ¬ Stable f₀)
    (hdeg : ∀ f : CubicForm k, Semistable f → ¬ Stable f → InOrbitClosure f f₀) :
    ClosedOrbit f₀ := by
  obtain ⟨hclosed, hsat⟩ := mumford_quotient k
  obtain ⟨q, ⟨hq, hqc⟩, he⟩ := hclosed f₀ hss
  have hqs : ¬ Stable q := fun h => hns (hsat q f₀ h hss fun d P h1 h2 => (he d P h1 h2).symm)
  exact hqc.of_sameOrbit (hqc f₀ hss (hdeg q hq hqs))

/-- `GITEquiv` holds along closures. -/
lemma GITEquiv.of_closure {f h : CubicForm k} (hh : Semistable h) (hc : InOrbitClosure f h) :
    ∀ (d : ℕ) (P : MvPolynomial Mon3 k), P.IsHomogeneous d → IsInvariant P →
      evalAt P f = 0 → evalAt P h = 0 :=
  fun d P hP hinv h0 => hc d P hP fun g => by rw [hinv g f, h0]

/-- easy half of (a): soundness cross-check of `HasLimit`. -/
theorem not_semistable_of_limit_zero [Infinite k] {f : CubicForm k} {ρ : OnePS k}
    (H : HasLimit ρ f 0) : ¬ Semistable f := by
  rintro ⟨d, P, hd, hP, hinv, hne⟩
  obtain ⟨F, hF, h0⟩ := H
  -- the one-variable polynomial `t ↦ P (ρ t • f)`
  let p : Polynomial k := eval₂ Polynomial.C F P
  have hp : ∀ t : k, p.eval t = eval (fun m => (F m).eval t) P := by
    intro t
    have := MvPolynomial.hom_eval₂ P Polynomial.C (Polynomial.evalRingHom t) F
    simp only [Polynomial.coe_evalRingHom] at this
    rw [show p.eval t = Polynomial.eval t (eval₂ Polynomial.C F P) from rfl, this, eval, coe_eval₂Hom]
    congr 1; ext; simp
  have hconst : ∀ t : kˣ, p.eval (t : k) = evalAt P f := by
    intro t
    rw [hp, ← hinv (ρ.toHom t) f, evalAt]
    simp only [hF]
  have hp0 : p.eval 0 = 0 := by
    rw [hp]
    have : (fun m => (F m).eval 0) = (0 : Mon3 → k) := by
      funext m; rw [← h0 m]; simp
    rw [this]
    have h := hP.eval_smul (0 : k) (0 : Mon3 → k)
    rwa [smul_zero, zero_pow hd.ne', zero_mul] at h
  have : p = Polynomial.C (evalAt P f) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := {x | x ≠ 0}) (fun x hx => ?_) (Set.finite_singleton (0:k)).infinite_compl
    simpa using hconst (Units.mk0 x hx)
  apply hne
  rw [this] at hp0; simpa using hp0

lemma evalAt_limit [Infinite k] {f h : CubicForm k} {ρ : OnePS k} (H : HasLimit ρ f h)
    (P : MvPolynomial Mon3 k) (c : k) (hc : ∀ t, evalAt P (ρ.toHom t • f) = c) :
    evalAt P h = c := by
  obtain ⟨F, hF, h0⟩ := H
  let p : Polynomial k := eval₂ Polynomial.C F P
  have hp : ∀ t : k, p.eval t = eval (fun m => (F m).eval t) P := by
    intro t
    have := MvPolynomial.hom_eval₂ P Polynomial.C (Polynomial.evalRingHom t) F
    simp only [Polynomial.coe_evalRingHom] at this
    rw [show p.eval t = Polynomial.eval t (eval₂ Polynomial.C F P) from rfl, this, eval, coe_eval₂Hom]
    congr 1; ext; simp
  have hconst : ∀ t : kˣ, p.eval (t : k) = c := by
    intro t
    rw [hp, ← hc t, evalAt]; simp only [hF]
  have : p = Polynomial.C c := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := {x | x ≠ 0}) (fun x hx => ?_) (Set.finite_singleton (0:k)).infinite_compl
    simpa using hconst (Units.mk0 x hx)
  have h1 := hp 0
  rw [this, Polynomial.eval_C] at h1
  rw [h1, evalAt]; simp only [h0]

lemma limit_fixed [Infinite k] {f h : CubicForm k} {ρ : OnePS k} (H : HasLimit ρ f h) (s : kˣ) :
    ρ.toHom s • h = h := by
  classical
  obtain ⟨F, hF, h0⟩ := H
  have hfin : Finite Mon3 := by
    refine Set.Finite.to_subtype (s := {m : Fin 4 →₀ ℕ | m.degree = 3}) ?_
    exact (Finsupp.finite_of_degree_le (σ := Fin 4) 3).subset fun m hm => le_of_eq hm
  have := Fintype.ofFinite (Mon3)
  let M : Mon3 → Mon3 → k := fun m n =>
    (subst (ρ.toHom s : Matrix (Fin 4) (Fin 4) k) (monomial n.1 1)).coeff m.1
  have hM : ∀ (q : CubicForm k) (m : Mon3),
      (ρ.toHom s • q).1.coeff m.1 = ∑ n, q.1.coeff n.1 * M m n := by
    intro q m
    have hq : q.1 = ∑ n : Mon3, q.1.coeff n.1 • monomial n.1 (1 : k) := by
      ext a
      simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, MvPolynomial.coeff_monomial]
      by_cases ha : a.degree = 3
      · rw [Finset.sum_eq_single (⟨a, ha⟩ : Mon3)]
        · simp
        · intro b _ hb
          have : b.1 ≠ a := fun e => hb (Subtype.ext e)
          simp [this, this.symm]
        · simp
      · rw [q.2.coeff_eq_zero ha, Finset.sum_eq_zero]
        intro b _
        have : b.1 ≠ a := fun e => ha (e ▸ b.2)
        simp [this, this.symm]
    rw [smul_val]
    conv_lhs => rw [hq]
    simp [M, map_sum, map_smul]
  apply Subtype.ext
  ext a
  by_cases ha : a.degree = 3
  swap
  · rw [(ρ.toHom s • h).2.coeff_eq_zero ha, h.2.coeff_eq_zero ha]
  let m : Mon3 := ⟨a, ha⟩
  have key : (∑ n, F n * Polynomial.C (M m n)) = (F m).comp (Polynomial.C (s : k) * Polynomial.X) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := {x | x ≠ 0}) (fun x hx => ?_) (Set.finite_singleton (0:k)).infinite_compl
    let t : kˣ := Units.mk0 x hx
    have e1 := hM (ρ.toHom t • f) m
    rw [← mul_smul, ← map_mul, hF] at e1
    simp only [hF] at e1
    simp only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X]
    simpa [t] using e1.symm
  have k0 := congrArg (Polynomial.eval 0) key
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, mul_zero, ← h0] at k0
  exact (hM h m).trans k0

lemma infinite_range [Infinite k] (ρ : OnePS k) (hρ : ∃ t, ρ.toHom t ≠ 1) :
    (Set.range ρ.toHom).Infinite := by
  intro hfin
  obtain ⟨t₀, ht₀⟩ := hρ
  apply ht₀
  have : Infinite kˣ := by
    have h := (Set.finite_singleton (0:k)).infinite_compl.to_subtype
    exact Infinite.of_injective (fun x : ({0}ᶜ : Set k) => Units.mk0 x.1 x.2)
      (fun a b hab => Subtype.ext (congrArg Units.val hab))
  have : Finite (Set.range ρ.toHom) := hfin
  obtain ⟨g, hg⟩ := Finite.exists_infinite_fiber (Set.rangeFactorization ρ.toHom)
  have hall : ∀ i j (t : kˣ), (ρ.toHom t : Matrix (Fin 4) (Fin 4) k) i j = (g.1 : Matrix _ _ k) i j := by
    intro i j t
    obtain ⟨n, p, hp⟩ := ρ.regular i j
    have hpe : p = Polynomial.X ^ n * Polynomial.C ((g.1 : Matrix _ _ k) i j) := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hg' : ((Set.rangeFactorization ρ.toHom) ⁻¹' {g}).Infinite := Set.infinite_coe_iff.mp hg
      refine (hg'.image (Units.val_injective.injOn)).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      have : ρ.toHom t = g.1 := congrArg Subtype.val (show Set.rangeFactorization ρ.toHom t = g from ht)
      rw [Set.mem_ofPred_eq, ← hp t, this, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
    have := hp t
    rw [hpe, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact mul_left_cancel₀ (pow_ne_zero n t.ne_zero) this
  apply Subtype.ext
  ext i j
  have h1 := hall i j 1
  rw [map_one] at h1
  exact (hall i j t₀).trans h1.symm

/-- easy half of (b). With the axiom this gives the full article Theorem 2.3(b). -/
theorem not_stable_of_limit [Infinite k] {f h : CubicForm k} {ρ : OnePS k}
    (hρ : ∃ t, ρ.toHom t ≠ 1) (H : HasLimit ρ f h) : ¬ Stable f := by
  rintro ⟨⟨hss, hcl⟩, hfin⟩
  have hcl' : InOrbitClosure f h := fun d P _ hv => evalAt_limit H P 0 fun t => hv _
  have hss' : Semistable h := by
    obtain ⟨d, P, hd, hP, hinv, hne⟩ := hss
    exact ⟨d, P, hd, hP, hinv, by rwa [evalAt_limit H P _ fun t => hinv (ρ.toHom t) f]⟩
  obtain ⟨g, c, hgc⟩ := hcl h hss' hcl'
  apply infinite_range ρ hρ
  -- conjugate the stabilizer
  refine (hfin.image fun x => g * x * g⁻¹).subset ?_
  rintro _ ⟨s, rfl⟩
  refine ⟨g⁻¹ * ρ.toHom s * g, ⟨1, ?_⟩, by group⟩
  have hfix := limit_fixed H s
  rw [hgc] at hfix
  change ρ.toHom s • ((c : k) • g • f) = (c : k) • g • f at hfix
  rw [smul_smul_form] at hfix
  have := smul_right_injective _ c.ne_zero hfix
  rw [mul_smul, mul_smul, this, inv_smul_smul, one_smul]
end CubicGIT
#print axioms CubicGIT.not_semistable_of_limit_zero
#print axioms CubicGIT.not_stable_of_limit
#print axioms CubicGIT.closedOrbit_of_degenerate
