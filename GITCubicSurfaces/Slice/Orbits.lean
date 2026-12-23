import GITCubicSurfaces.Defs.Slice

/-!
# Closed orbits on the slice

Blueprint M7.5 to M7.7 (article Proposition `slicestab`). No project axiom is used.
-/

open MvPolynomial

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- Correction of a product of torus coordinates by roots of unity. -/
lemma exists_correction {U V b : Fin 3 → k} (hb : (∏ i, b i) ^ 6 = 1)
    (h3 : (∃ i, U i = 0) ∨ (∏ i, b i) ^ 3 = 1) (h2 : (∃ i, V i = 0) ∨ (∏ i, b i) ^ 2 = 1) :
    ∃ b' : Fin 3 → k, ∏ i, b' i = 1 ∧ ∀ i, b' i ^ 3 * U i = b i ^ 3 * U i ∧
      b' i ^ 2 * V i = b i ^ 2 * V i := by
  set ζ := ∏ i, b i with hζ
  obtain ⟨i, hi⟩ : ∃ i, U i = 0 ∨ ζ ^ 3 = 1 := by
    rcases h3 with ⟨i, hi⟩ | h
    exacts [⟨i, .inl hi⟩, ⟨0, .inr h⟩]
  obtain ⟨j, hj⟩ : ∃ j, V j = 0 ∨ ζ ^ 2 = 1 := by
    rcases h2 with ⟨i, hi⟩ | h
    exacts [⟨i, .inl hi⟩, ⟨0, .inr h⟩]
  refine ⟨fun l => b l * (if l = i then ζ ^ 3 else 1) * (if l = j then ζ ^ 2 else 1), ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hζ]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    linear_combination hb
  · have e1 : (if l = j then ζ ^ 2 else 1) ^ 3 = 1 := by
      split_ifs
      · linear_combination hb
      · ring
    have e2 : (if l = i then ζ ^ 3 else 1) ^ 3 * U l = U l := by
      split_ifs with h
      · rcases hi with hi | hi
        · rw [h, hi, mul_zero]
        · rw [hi]; ring
      · ring
    rw [mul_pow, mul_pow, e1]; linear_combination b l ^ 3 * e2
  · have e1 : (if l = i then ζ ^ 3 else 1) ^ 2 = 1 := by
      split_ifs
      · linear_combination hb
      · ring
    have e2 : (if l = j then ζ ^ 2 else 1) ^ 2 * V l = V l := by
      split_ifs with h
      · rcases hj with hj | hj
        · rw [h, hj, mul_zero]
        · rw [hj]; ring
      · ring
    rw [mul_pow, mul_pow, e1]; linear_combination b l ^ 2 * e2

/-- The orbits of the torus on the locus where all pairs `(u_i, v_i)` are nonzero are closed. -/
lemma torus_closed [IsAlgClosed k] {r r' : Fin 3 ⊕ Fin 3 → k}
    (hr : ∀ i, (r (.inl i), r (.inr i)) ≠ (0, 0))
    (H : ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
      (∀ b : Fin 3 → k, ∏ i, b i = 1 → eval (tact b r) P = 0) → eval r' P = 0) :
    ∃ b : Fin 3 → k, ∏ i, b i = 1 ∧ r' = tact b r := by
  -- invariant polynomials take the same value
  have inv : ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
      (∀ b : Fin 3 → k, ∏ i, b i = 1 → eval (tact b r) P = eval r P) → eval r' P = eval r P := by
    intro P hP
    have := H (P - C (eval r P)) fun b hb => by rw [map_sub, eval_C, hP b hb, sub_self]
    rwa [map_sub, eval_C, sub_eq_zero] at this
  -- the coordinates `u_i²`, `v_i³`
  let m : (Fin 3 ⊕ Fin 3 → k) → Fin 3 → Bool → k := fun s i e =>
    if e then s (.inl i) ^ 2 else s (.inr i) ^ 3
  have hm : ∀ e : Fin 3 → Bool, ∏ i, m r' i (e i) = ∏ i, m r i (e i) := by
    intro e
    have h := inv (∏ i, if e i then X (.inl i) ^ 2 else X (.inr i) ^ 3) fun b hb => by
      rw [map_prod, map_prod]
      have : ∀ i, eval (tact b r) (if e i then X (.inl i) ^ 2 else X (.inr i) ^ 3) =
          b i ^ 6 * eval r (if e i then X (.inl i) ^ 2 else X (.inr i) ^ 3) := fun i => by
        split_ifs <;> simp [tact] <;> ring
      simp only [this, Finset.prod_mul_distrib, Finset.prod_pow, hb, one_pow, one_mul]
    rw [map_prod, map_prod] at h
    convert h using 2 with i _ i _ <;> simp only [m] <;> split_ifs <;> simp
  have hU : ∏ i, r' (.inl i) = ∏ i, r (.inl i) := by
    have h := inv (∏ i, X (.inl i)) fun b hb => by
      simp only [map_prod, eval_X, tact, Sum.elim_inl, Finset.prod_mul_distrib, Finset.prod_pow, hb]
      ring
    simpa using h
  have hV : ∏ i, r' (.inr i) = ∏ i, r (.inr i) := by
    have h := inv (∏ i, X (.inr i)) fun b hb => by
      simp only [map_prod, eval_X, tact, Sum.elim_inr, Finset.prod_mul_distrib, Finset.prod_pow, hb]
      ring
    simpa using h
  have hne : ∀ i, ∃ e, m r i e ≠ 0 := fun i => by
    by_contra h
    push Not at h
    have h1 := h true; have h2 := h false
    simp only [m, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    exact hr i (Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp h1) (pow_eq_zero_iff three_ne_zero |>.mp h2))
  choose e he using hne
  have hprod : ∏ i, m r i (e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => he i
  have he' : ∀ i, m r' i (e i) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp (by rw [hm e]; exact hprod) i (Finset.mem_univ i)
  let l : Fin 3 → k := fun i => m r' i (e i) / m r i (e i)
  have hl0 : ∀ i, l i ≠ 0 := fun i => div_ne_zero (he' i) (he i)
  have hl1 : ∏ i, l i = 1 := by
    simp only [l, Finset.prod_div_distrib, hm e, div_self hprod]
  have hl : ∀ i c, m r' i c = l i * m r i c := by
    intro i c
    have h1 := hm (Function.update e i c)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : ∀ s, ∏ j ∈ Finset.univ.erase i, m s j (Function.update e i c j) =
        ∏ j ∈ Finset.univ.erase i, m s j (e j) := fun s =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h2, h2, Function.update_self] at h1
    have h3 := hm e
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h3
    have h4 : ∏ j ∈ Finset.univ.erase i, m r' j (e j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => he' j
    have h5 : m r' i (e i) = l i * m r i (e i) := by simp only [l]; field_simp [he i]
    rw [h5] at h3
    have h6 : ∏ j ∈ Finset.univ.erase i, m r j (e j) =
        l i * ∏ j ∈ Finset.univ.erase i, m r' j (e j) :=
      mul_left_cancel₀ (he i) (by linear_combination -h3)
    rw [h6] at h1
    exact mul_right_cancel₀ h4 (by linear_combination h1)
  -- roots
  have hb : ∀ i, ∃ b : k, b ^ 6 = l i ∧ r' (.inl i) = b ^ 3 * r (.inl i) ∧
      r' (.inr i) = b ^ 2 * r (.inr i) := by
    intro i
    have h1 : r' (.inl i) ^ 2 = l i * r (.inl i) ^ 2 := hl i true
    have h2 : r' (.inr i) ^ 3 = l i * r (.inr i) ^ 3 := hl i false
    by_cases hu : r (.inl i) = 0
    · have hu' : r' (.inl i) = 0 := by
        rw [hu] at h1; exact pow_eq_zero_iff two_ne_zero |>.mp (by rw [h1]; ring)
      have hv : r (.inr i) ≠ 0 := fun hv => hr i (Prod.ext hu hv)
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (r' (.inr i) / r (.inr i)) two_pos
      refine ⟨b, ?_, by rw [hu, hu', mul_zero], by rw [hb]; field_simp⟩
      have : b ^ 6 = (r' (.inr i) / r (.inr i)) ^ 3 := by rw [← hb]; ring
      rw [this, div_pow, h2]; field_simp
    · by_cases hv : r (.inr i) = 0
      · have hv' : r' (.inr i) = 0 := by
          rw [hv] at h2; exact pow_eq_zero_iff three_ne_zero |>.mp (by rw [h2]; ring)
        obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (r' (.inl i) / r (.inl i)) three_pos
        refine ⟨b, ?_, by rw [hb]; field_simp, by rw [hv, hv', mul_zero]⟩
        have : b ^ 6 = (r' (.inl i) / r (.inl i)) ^ 2 := by rw [← hb]; ring
        rw [this, div_pow, h1]; field_simp
      · obtain ⟨α, hα⟩ : ∃ α, α = r' (.inl i) / r (.inl i) := ⟨_, rfl⟩
        obtain ⟨β, hβ⟩ : ∃ β, β = r' (.inr i) / r (.inr i) := ⟨_, rfl⟩
        have a2 : α ^ 2 = l i := by rw [hα, div_pow, h1]; field_simp
        have b3 : β ^ 3 = l i := by rw [hβ, div_pow, h2]; field_simp
        have hα0 : α ≠ 0 := fun h => hl0 i (by rw [← a2, h]; ring)
        have hβ0 : β ≠ 0 := fun h => hl0 i (by rw [← b3, h]; ring)
        have c3 : (α / β) ^ 3 = α := by
          rw [div_pow, b3, ← a2]; field_simp
        have c2 : (α / β) ^ 2 = β := by
          rw [div_pow, a2, ← b3]; field_simp
        refine ⟨α / β, ?_, ?_, ?_⟩
        · rw [show (α / β) ^ 6 = ((α / β) ^ 3) ^ 2 by ring, c3, a2]
        · rw [c3, hα]; field_simp
        · rw [c2, hβ]; field_simp
  choose b hb6 hbu hbv using hb
  obtain ⟨b', hb', hb''⟩ := exists_correction (U := fun i => r (.inl i)) (V := fun i => r (.inr i))
    (b := b) (by rw [← Finset.prod_pow]; simp only [hb6, hl1])
    (by
      by_cases h : ∃ i, r (.inl i) = 0
      · exact .inl h
      · push Not at h
        right
        have h1 : ∏ i, r (.inl i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h i
        rw [Finset.prod_congr rfl fun i _ => hbu i, Finset.prod_mul_distrib, Finset.prod_pow] at hU
        exact mul_right_cancel₀ h1 (by rw [hU, one_mul]))
    (by
      by_cases h : ∃ i, r (.inr i) = 0
      · exact .inl h
      · push Not at h
        right
        have h1 : ∏ i, r (.inr i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h i
        rw [Finset.prod_congr rfl fun i _ => hbv i, Finset.prod_mul_distrib, Finset.prod_pow] at hV
        exact mul_right_cancel₀ h1 (by rw [hV, one_mul]))
  refine ⟨b', hb', ?_⟩
  funext x
  rcases x with i | i
  · exact (hbu i).trans (hb'' i).1.symm
  · exact (hbv i).trans (hb'' i).2.symm

lemma finite_pow_mul (n : ℕ) (hn : 0 < n) {c : k} (hc : c ≠ 0) (d : k) : {x : k | x ^ n * c = d}.Finite := by
  have hp : (Polynomial.X ^ n - Polynomial.C (d / c) : Polynomial k) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hn _
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [← hx]; field_simp; ring

/-- Prop. `slicestab` (a), (b). -/
theorem thmC_slicestab [IsAlgClosed k] [CharZero k] (s : Fin 3 ⊕ Fin 3 → k) :
    ((∀ i, (s (.inl i), s (.inr i)) ≠ (0, 0)) →
      (∀ s', (∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
          (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval s' P = 0) →
        ∃ σ a, ∏ i, a i = 1 ∧ s' = sliceAct σ a s) ∧
      {h : Equiv.Perm (Fin 3) × (Fin 3 → k) | ∏ i, h.2 i = 1 ∧ sliceAct h.1 h.2 s = s}.Finite) ∧
    ((∃ i, (s (.inl i), s (.inr i)) = (0, 0)) →
      ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
        (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval 0 P = 0) := by
  classical
  refine ⟨fun hs => ⟨fun s' H => ?_, ?_⟩, ?_⟩
  · -- one of the six torus orbits
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k,
        (∀ b : Fin 3 → k, ∏ i, b i = 1 → eval (tact b (pact σ s)) P = 0) → eval s' P = 0 := by
      by_contra hcon
      push Not at hcon
      choose P hP hP' using hcon
      refine Finset.prod_ne_zero_iff.mpr (fun σ (_ : σ ∈ Finset.univ) => hP' σ) ?_
      rw [← map_prod]
      refine H _ fun σ a ha => ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ σ) ?_
      rw [sliceAct_eq]
      exact hP σ _ (by rw [prod_comp_symm, ha])
    obtain ⟨b, hb, hb'⟩ := torus_closed (r := pact σ s) (fun i => hs (σ.symm i)) hσ
    refine ⟨σ, b ∘ σ, by rw [← hb]; exact Equiv.prod_comp σ b, ?_⟩
    rw [hb', sliceAct_eq]
    congr 1
    funext i; simp
  · let S : Equiv.Perm (Fin 3) → Fin 3 → Set k := fun σ j =>
      {x | x ^ 3 * s (.inl j) = s (.inl (σ j)) ∧ x ^ 2 * s (.inr j) = s (.inr (σ j))}
    have hS : ∀ σ j, (S σ j).Finite := by
      intro σ j
      by_cases hu : s (.inl j) = 0
      · have hv : s (.inr j) ≠ 0 := fun hv => hs j (Prod.ext hu hv)
        exact (finite_pow_mul 2 two_pos hv _).subset fun x hx => hx.2
      · exact (finite_pow_mul 3 three_pos hu _).subset fun x hx => hx.1
    refine (Set.finite_iUnion fun σ : Equiv.Perm (Fin 3) =>
      (Set.finite_singleton σ).prod (Set.Finite.pi' (hS σ))).subset ?_
    rintro ⟨σ, a⟩ ⟨-, h⟩
    refine Set.mem_iUnion.mpr ⟨σ, rfl, fun j => ⟨?_, ?_⟩⟩
    · have := congrFun h (.inl (σ j)); simpa [sliceAct] using this
    · have := congrFun h (.inr (σ j)); simpa [sliceAct] using this
  · rintro ⟨i, hi⟩ P hP
    have hu : s (.inl i) = 0 := congrArg Prod.fst hi
    have hv : s (.inr i) = 0 := congrArg Prod.snd hi
    let q : Polynomial k := aeval (Sum.elim (fun j => Polynomial.X ^ 3 * Polynomial.C (s (.inl j)))
      (fun j => Polynomial.X ^ 2 * Polynomial.C (s (.inr j)))) P
    have hq : ∀ t : k, q.eval t = eval (Sum.elim (fun j => t ^ 3 * s (.inl j))
        (fun j => t ^ 2 * s (.inr j))) P := by
      intro t
      have : (Polynomial.evalRingHom t).comp (aeval (Sum.elim
          (fun j => Polynomial.X ^ 3 * Polynomial.C (s (.inl j)))
          (fun j => Polynomial.X ^ 2 * Polynomial.C (s (.inr j)))) :
            MvPolynomial (Fin 3 ⊕ Fin 3) k →ₐ[k] Polynomial k).toRingHom =
          eval (Sum.elim (fun j => t ^ 3 * s (.inl j)) (fun j => t ^ 2 * s (.inr j))) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · rintro (j | j) <;> simp <;> ring
      exact DFunLike.congr_fun this P
    have hz : q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (s := {x | x ≠ 0}) (fun t ht => ?_)
        (Set.finite_singleton (0 : k)).infinite_compl)
      simp only [Set.mem_ofPred_eq] at ht
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hq,
        ← hP 1 (fun j => if j = i then (t ^ 2)⁻¹ else t) ?_, ← tact_eq_sliceAct]
      · congr 1
        congr 1
        funext x
        rcases x with j | j
        · by_cases hj : j = i
          · subst hj; simp [tact, hu]
          · simp [tact, hj]
        · by_cases hj : j = i
          · subst hj; simp [tact, hv]
          · simp [tact, hj]
      · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_eq',
          Finset.filter_ne']
        simp [Finset.card_erase_of_mem, ht]
    have h0 := hq 0
    rw [hz, Polynomial.eval_zero] at h0
    rw [h0]
    congr 1
    congr 1
    funext x; rcases x with j | j <;> simp

end CubicGIT
