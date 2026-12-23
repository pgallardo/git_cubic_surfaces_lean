import GITCubicSurfaces.Luna.Weights
import TauCeti.RingTheory.Invariant.FiniteType

/-!
# Finite generation of `ringB 1`, and its points

Blueprint M8.3, continued.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

variable (k) in
/-- Functions on `Y1`. -/
noncomputable abbrev C1 : Subalgebra k (Y1 k → k) := ringC 1

variable (k) in
/-- Functions invariant under the torus. -/
noncomputable def CT : Subalgebra k (Y1 k → k) where
  carrier := {F | F ∈ C1 k ∧ ∀ t p, F (rt t p) = F p}
  mul_mem' := fun ha hb => ⟨Subalgebra.mul_mem _ ha.1 hb.1, fun t p => by
    rw [Pi.mul_apply, Pi.mul_apply, ha.2, hb.2]⟩
  add_mem' := fun ha hb => ⟨Subalgebra.add_mem _ ha.1 hb.1, fun t p => by
    rw [Pi.add_apply, Pi.add_apply, ha.2, hb.2]⟩
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun _ _ => rfl⟩

lemma mon_mem_CT {m : Option Idx → ℕ} (h : trivWt (wtm m) = 0) : mon m ∈ CT k :=
  ⟨mon_mem m, fun t p => by rw [mon_rt, ch_of_triv h, one_mul]⟩

lemma eval_zc (P : MvPolynomial (Option Idx) k) (p : Y1 k) :
    eval (fun i => zc i p) P = ∑ m ∈ P.support, P.coeff m * mon (⇑m) p := by
  rw [eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mon, Finset.prod_apply]; rfl

section CharZero
variable [CharZero k]

variable (k) in
/-- Translation by `τ₀`, as a linear operator on functions. -/
noncomputable def T₀ : Module.End k (Y1 k → k) where
  toFun F := fun p => F (rt (τ₀ k) p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma aeval_T₀_mul {b : Y1 k → k} (hb : b ∈ CT k) (p : Polynomial k) (F : Y1 k → k) :
    Polynomial.aeval (T₀ k) p (b * F) = b * Polynomial.aeval (T₀ k) p F := by
  have h1 : ∀ F, T₀ k (b * F) = b * T₀ k F := fun F => funext fun x => by
    change b (rt _ x) * F (rt _ x) = b x * F (rt _ x); rw [hb.2]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, mul_add]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    have : ∀ n, ((T₀ k) ^ n) (b * F) = b * ((T₀ k) ^ n) F := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h1, Module.End.mul_apply]
    rw [this, mul_smul_comm]

lemma aeval_T₀_eigen {F : Y1 k → k} {l : k} (h : T₀ k F = l • F) (p : Polynomial k) :
    Polynomial.aeval (T₀ k) p F = p.eval l • F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      Polynomial.eval_monomial]
    have : ∀ n, ((T₀ k) ^ n) F = l ^ n • F := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
    rw [this, smul_smul]

lemma T₀_mon (m : Option Idx → ℕ) : T₀ k (mon m) = ch (wtm m) (τ₀ k) • mon m :=
  funext fun p => mon_rt m _ p

/-- A polynomial with value 1 at 1 and 0 at the other elements of `S`. -/
lemma exists_sep (S : Finset k) : ∃ p : Polynomial k, p.eval 1 = 1 ∧ ∀ l ∈ S, l ≠ 1 → p.eval l = 0 := by
  classical
  refine ⟨∏ l ∈ S.erase 1, (Polynomial.C (1 - l)⁻¹ * (Polynomial.X - Polynomial.C l)), ?_, ?_⟩
  · rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun l hl => ?_
    have : 1 - l ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hl).symm
    simp [this]
  · intro l hl h1
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h1, hl⟩) (by simp)

/-- The projection to the invariants of the torus, on one function. -/
lemma proj_mem {F : Y1 k → k} (hF : F ∈ C1 k) (A : Submodule k (Y1 k → k))
    (hA : ∀ m, trivWt (wtm m) = 0 → mon m ∈ A) :
    ∃ S : Finset k, ∀ p : Polynomial k, (∀ l ∈ S, l ≠ 1 → p.eval l = 0) →
      Polynomial.aeval (T₀ k) p F ∈ A := by
  classical
  obtain ⟨P, hP⟩ := exists_zpoly hF
  refine ⟨P.support.image fun m : Option Idx →₀ ℕ => ch (wtm ⇑m) (τ₀ k), fun p hp => ?_⟩
  have h1 : F = ∑ m ∈ P.support, P.coeff m • mon ⇑m := by
    funext x; rw [hP, eval_zc, Finset.sum_apply]; rfl
  rw [h1, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [map_smul, aeval_T₀_eigen (T₀_mon _)]
  refine Submodule.smul_mem _ _ ?_
  by_cases h : ch (wtm ⇑m) (τ₀ k) = 1
  · exact Submodule.smul_mem _ _ (hA _ (triv_of_ch h))
  · rw [hp _ (Finset.mem_image_of_mem _ hm) h, zero_smul]; exact Submodule.zero_mem _

lemma aeval_T₀_CT {b : Y1 k → k} (hb : b ∈ CT k) {p : Polynomial k} (hp : p.eval 1 = 1) :
    Polynomial.aeval (T₀ k) p b = b := by
  rw [aeval_T₀_eigen (l := 1) (funext fun x => by rw [one_smul]; exact hb.2 _ x), hp, one_smul]

/-- The invariants of the torus are spanned by monomials. -/
lemma CT_induction {F : Y1 k → k} (hF : F ∈ CT k) (A : Submodule k (Y1 k → k))
    (hA : ∀ m, trivWt (wtm m) = 0 → mon m ∈ A) : F ∈ A := by
  obtain ⟨S, hS⟩ := proj_mem hF.1 A hA
  obtain ⟨p, hp, hpS⟩ := exists_sep S
  have := hS p hpS
  rwa [aeval_T₀_CT hF hp] at this

/-- The invariants of the torus are finitely generated. -/
instance CT_finiteType : Algebra.FiniteType k (CT k) := by
  classical
  let f : (Option Idx → ℕ) →+ ℤ × ℤ × ℤ := trivWt.comp wtm
  obtain ⟨G, hG, hGf⟩ := (AddSubmonoid.fg_iff _).1 (AddSubmonoid.fg_eqLocusM f 0)
  have hGt : ∀ m ∈ G, trivWt (wtm m) = 0 := fun m hm => by
    have : m ∈ f.eqLocusM 0 := by rw [← hG]; exact AddSubmonoid.subset_closure hm
    exact this
  have hadj : CT k = Algebra.adjoin k (mon '' G) := by
    apply le_antisymm
    · intro F hF
      have hA : ∀ m, trivWt (wtm m) = 0 →
          (mon m : Y1 k → k) ∈ Algebra.adjoin k (mon '' G) := by
        intro m hm
        have h1 : m ∈ AddSubmonoid.closure G := by rw [hG]; exact hm
        induction h1 using AddSubmonoid.closure_induction with
        | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
        | zero => convert Subalgebra.one_mem _ using 1; simp [mon]
        | add x y hx hy ihx ihy =>
          have hx' : trivWt (wtm x) = 0 := by rw [hG] at hx; exact hx
          have hy' : trivWt (wtm y) = 0 := by rw [hG] at hy; exact hy
          have : (mon (x + y) : Y1 k → k) = mon x * mon y := by
            simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
          rw [this]; exact Subalgebra.mul_mem _ (ihx hx') (ihy hy')
      exact CT_induction hF (Subalgebra.toSubmodule (Algebra.adjoin k (mon '' G))) hA
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨m, hm, rfl⟩
      exact mon_mem_CT (hGt m hm)
  rw [← Subalgebra.fg_iff_finiteType, hadj]
  exact ⟨(hGf.image mon).toFinset, by rw [Set.Finite.coe_toFinset]⟩

/-- A proper ideal of `CT` generates a proper ideal of `C1`. -/
lemma map_ne_top (n : Ideal (CT k)) (hn : n ≠ ⊤) :
    n.map (Subalgebra.inclusion (show CT k ≤ C1 k from fun _ h => h.1)).toRingHom ≠ ⊤ := by
  classical
  intro h
  apply hn
  rw [Ideal.eq_top_iff_one] at h ⊢
  rw [Ideal.map, Ideal.span, Submodule.mem_span_set'] at h
  obtain ⟨N, c, b, hsum⟩ := h
  have hb : ∀ i, ∃ b' : CT k, b' ∈ n ∧ b'.1 = (b i).1.1 := fun i => by
    obtain ⟨b', hb', e⟩ := (b i).2
    exact ⟨b', hb', congrArg Subtype.val e⟩
  choose b' hb'n hb' using hb
  choose S hS using fun i => proj_mem (c i).2 (Subalgebra.toSubmodule (CT k)) (fun m hm => mon_mem_CT hm)
  obtain ⟨p, hp, hpS⟩ := exists_sep (Finset.univ.biUnion S)
  have hc : ∀ i, Polynomial.aeval (T₀ k) p (c i).1 ∈ CT k := fun i =>
    hS i p fun l hl => hpS l (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hl⟩)
  have h1 : (1 : Y1 k → k) = ∑ i, (b' i).1 * (c i).1 := by
    have := congrArg Subtype.val hsum
    rw [show ((1 : C1 k)).1 = (1 : Y1 k → k) from rfl] at this
    rw [← this]
    refine (map_sum (C1 k).val _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb', mul_comm]; rfl
  have h2 := aeval_T₀_CT (Subalgebra.one_mem (CT k)) hp
  rw [h1, map_sum] at h2
  have h3 : (1 : CT k) = ∑ i, b' i * ⟨_, hc i⟩ := by
    apply Subtype.ext
    refine Eq.trans ?_ (map_sum (CT k).val _ _).symm
    change (1 : Y1 k → k) = _
    rw [h1, ← h2]
    exact Finset.sum_congr rfl fun i _ => aeval_T₀_mul (b' i).2 p _
  rw [h3]
  exact Ideal.sum_mem _ fun i _ => n.mul_mem_right _ (hb'n i)

/-! ### The symmetric group -/

lemma pact_mul (σ τ : Equiv.Perm (Fin 3)) (s : Fin 3 ⊕ Fin 3 → k) : pact (σ * τ) s = pact σ (pact τ s) := by
  funext x; rcases x with i | i <;> rfl

lemma det_hMat_perm (σ : Equiv.Perm (Fin 3)) : (hMat σ (1 : Fin 3 → k)).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (hMat_mul σ⁻¹ σ (1 : Fin 3 → k))
  rw [Matrix.det_mul, h, mul_zero, inv_mul_cancel, hMat_one, Matrix.det_one] at this
  exact zero_ne_one this

noncomputable instance permY1 : MulAction (Equiv.Perm (Fin 3)) (Y1 k) where
  smul σ p := ⟨(p.1.1 * hMat σ⁻¹ 1, pact σ p.1.2), by
    rw [Matrix.det_mul]; exact mul_ne_zero p.2.1 (det_hMat_perm _), by simp⟩
  one_smul p := Subtype.ext (Prod.ext (by
    change p.1.1 * hMat (1 : Equiv.Perm (Fin 3))⁻¹ 1 = _; rw [inv_one, hMat_one, mul_one])
    (by funext x; rcases x with i | i <;> rfl))
  mul_smul σ τ p := Subtype.ext (Prod.ext (by
    change p.1.1 * hMat (σ * τ)⁻¹ 1 = p.1.1 * hMat τ⁻¹ 1 * hMat σ⁻¹ 1
    rw [Matrix.mul_assoc, hMat_mul, _root_.mul_inv_rev]) (pact_mul σ τ _))

lemma perm_fst (σ : Equiv.Perm (Fin 3)) (p : Y1 k) : (σ • p).1.1 = p.1.1 * hMat σ⁻¹ 1 := rfl
lemma perm_snd (σ : Equiv.Perm (Fin 3)) (p : Y1 k) : (σ • p).1.2 = pact σ p.1.2 := rfl

lemma rel_perm (σ : Equiv.Perm (Fin 3)) (p : Y1 k) : Rel p.1 (σ • p).1 :=
  ⟨1, σ, 1, one_ne_zero, by simp, by
    rw [perm_fst, one_smul, Matrix.mul_assoc, hMat_mul, inv_mul_cancel, hMat_one, Matrix.mul_one], by
    rw [perm_snd, sliceAct_eq]
    funext x; rcases x with i | i <;> simp [tact, pact]⟩

lemma smul_hMat (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) :
    d • hMat σ a = hMat σ 1 * (d • hMat 1 a) := by
  rw [Matrix.mul_smul, hMat_mul, mul_one]

/-- `Rel` is generated by the torus and the permutations. -/
lemma rel_iff (p p' : Y1 k) : Rel p.1 p'.1 ↔ ∃ (σ : Equiv.Perm (Fin 3)) (t : Tor k), p = rt t (σ⁻¹ • p') := by
  constructor
  · rintro ⟨d, σ, a, hd, ha, h1, h2⟩
    refine ⟨σ, ⟨(d, a), hd, ha⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change p.1.1 = (σ⁻¹ • p').1.1 * (d • hMat 1 a)
      rw [perm_fst, inv_inv, Matrix.mul_assoc, ← smul_hMat, h1]
    · change p.1.2 = tact a⁻¹ (pact σ⁻¹ p'.1.2)
      have ha' : ∀ i, a i ≠ 0 := fun i => Tor.ne ⟨(d, a), hd, ha⟩ i
      rw [h2, sliceAct_eq', ← pact_mul, inv_mul_cancel]
      have := tact_inv (a := a⁻¹) (fun i => inv_ne_zero (ha' i)) p.1.2
      rw [inv_inv] at this
      exact (this.symm.trans (congrArg _ (by funext x; rcases x with i | i <;> rfl)))
  · rintro ⟨σ, ⟨⟨d, a⟩, hd, ha⟩, rfl⟩
    refine ⟨d, σ, a, hd, ha, ?_, ?_⟩
    · change (σ⁻¹ • p').1.1 * (d • hMat 1 a) = _
      rw [perm_fst, inv_inv, Matrix.mul_assoc, ← smul_hMat]
    · change _ = sliceAct σ a (tact a⁻¹ (pact σ⁻¹ p'.1.2))
      have ha' : ∀ i, a i ≠ 0 := fun i => Tor.ne ⟨(d, a), hd, ha⟩ i
      rw [sliceAct_eq', tact_inv ha', ← pact_mul, mul_inv_cancel]
      funext x; rcases x with i | i <;> rfl

/-- Permutations normalize the torus. -/
lemma perm_rt (σ : Equiv.Perm (Fin 3)) (t : Tor k) (p : Y1 k) : ∃ t', σ • rt t p = rt t' (σ • p) := by
  obtain ⟨⟨d, a⟩, hd, ha⟩ := t
  refine ⟨⟨(d, a ∘ σ.symm), hd, by rw [prod_comp_symm, ha]⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change p.1.1 * (d • hMat 1 a) * hMat σ⁻¹ 1 = p.1.1 * hMat σ⁻¹ 1 * (d • hMat 1 (a ∘ σ.symm))
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, hMat_mul]
    congr 2
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change ∑ l, hMat 1 a i l * hMat σ⁻¹ 1 l 3 = hMat (σ⁻¹ * 1) _ i 3
      simp only [hMat_last, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [hMat_cast, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Pi.one_apply, mul_one, Equiv.Perm.one_apply]
      rfl
  · funext x; rcases x with i | i <;> rfl

lemma C1_perm (σ : Equiv.Perm (Fin 3)) {F : Y1 k → k} (hF : F ∈ C1 k) : (fun p => F (σ⁻¹ • p)) ∈ C1 k := by
  refine ringC_comp (C1 k) (fun p : Y1 k => σ⁻¹ • p) (fun i j => ?_) (fun i => ?_) ?_ ?_ hF
  · have : (fun x : Y1 k => (σ⁻¹ • x).1.1 i j) = ∑ l, (fun x : Y1 k => x.1.1 i l * hMat σ⁻¹⁻¹ 1 l j) := by
      funext x; rw [perm_fst, Matrix.mul_apply, Finset.sum_apply]
    rw [this]
    exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (entry_mem i l) (Subalgebra.algebraMap_mem _ _)
  · rcases i with i | i
    · exact coord_mem (.inl (σ⁻¹.symm i))
    · exact coord_mem (.inr (σ⁻¹.symm i))
  · have : (fun x : Y1 k => ((σ⁻¹ • x).1.1.det)⁻¹) =
        fun x : Y1 k => (x.1.1.det)⁻¹ * ((hMat σ⁻¹⁻¹ (1 : Fin 3 → k)).det)⁻¹ := by
      funext x; rw [perm_fst, Matrix.det_mul, mul_inv]
    rw [this]
    exact Subalgebra.mul_mem _ detInv_mem (Subalgebra.algebraMap_mem _ _)
  · simp only [map_one, inv_one]; exact Subalgebra.one_mem _

lemma CT_perm (σ : Equiv.Perm (Fin 3)) (F : Y1 k → k) (hF : F ∈ CT k) : (fun p => F (σ⁻¹ • p)) ∈ CT k :=
  ⟨C1_perm σ hF.1, fun t p => by
    obtain ⟨t', ht'⟩ := perm_rt σ⁻¹ t p
    change F (σ⁻¹ • rt t p) = F (σ⁻¹ • p)
    rw [ht', hF.2]⟩

/-- The symmetric group in the universe of `k`. -/
abbrev PermU (_ : Type u) : Type u := ULift.{u} (Equiv.Perm (Fin 3))

noncomputable instance : MulSemiringAction (PermU k) (CT k) := actOn (CT k) fun g F hF => CT_perm g.down F hF

instance : SMulCommClass (PermU k) k (CT k) := ⟨fun _ _ _ => rfl⟩

lemma mem_B1_iff (F : Y1 k → k) : F ∈ ringB (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k) ↔
    F ∈ CT k ∧ ∀ (σ : Equiv.Perm (Fin 3)) p, F (σ⁻¹ • p) = F p := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun t p => h.2 _ _ (rel_rt t p)⟩, fun σ p => (h.2 _ _ (rel_perm _ p)).symm⟩
  · rintro ⟨h, h'⟩
    refine ⟨h.1, fun p p' hp => ?_⟩
    obtain ⟨σ, t, rfl⟩ := (rel_iff p p').mp hp
    rw [h.2, h']

variable (k) in
/-- `ringB 1` as the invariants of `S₃` in `CT`. -/
noncomputable def eB : FixedPoints.subalgebra k (CT k) (PermU k) →ₐ[k] ringB (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k) where
  toFun F := ⟨F.1.1, (mem_B1_iff _).mpr ⟨F.1.2, fun σ p => congrFun (congrArg Subtype.val (F.2 ⟨σ⟩)) p⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma eB_surjective : Function.Surjective (eB k) := fun F =>
  ⟨⟨⟨F.1, ((mem_B1_iff _).mp F.2).1⟩, fun σ => Subtype.ext (funext fun p =>
    ((mem_B1_iff _).mp F.2).2 σ.down p)⟩, rfl⟩

instance B1_finiteType : Algebra.FiniteType k (ringB (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k)) :=
  .of_surjective (eB k) eB_surjective

lemma point_ext {R : Type u} [CommRing R] [Algebra k R] {x y : R →ₐ[k] k}
    (h : ∀ r, x r = 0 → y r = 0) : x = y := by
  ext r
  have := h (r - algebraMap k R (x r)) (by simp)
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
  exact this.symm

/-- Points of the ring of invariants of a finite group lift to maximal ideals. -/
lemma exists_over_fixed {R : Type u} [CommRing R] [Algebra k R] (G : Type u) [Group G] [Finite G]
    [MulSemiringAction G R] [SMulCommClass G k R] (x : FixedPoints.subalgebra k R G →ₐ[k] k) :
    ∃ Q : Ideal R, Q.IsMaximal ∧ ∀ b : FixedPoints.subalgebra k R G, x b = 0 → b.1 ∈ Q := by
  haveI hmax : (RingHom.ker x.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective x.toRingHom
    (fun c => ⟨algebraMap k _ c, x.commutes c⟩)
  haveI : Algebra.IsIntegral (FixedPoints.subalgebra k R G) R := Algebra.IsInvariant.isIntegral _ R G
  have hinj : Function.Injective (algebraMap (FixedPoints.subalgebra k R G) R) := Subtype.val_injective
  obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (R := FixedPoints.subalgebra k R G) (S := R) (RingHom.ker x.toRingHom) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨Q, hQ, fun b hb => ?_⟩
  have h1 : b ∈ RingHom.ker x.toRingHom := hb
  rw [← hQx] at h1
  exact h1

/-- The points of `ringB 1` are the points of `Y1`. -/
lemma B1_exists_pt [IsAlgClosed k] (x : ringB (1 : MvPolynomial (Fin 3 ⊕ Fin 3) k) →ₐ[k] k) :
    ∃ p, x = evPt _ p := by
  obtain ⟨Q, hQ, hQx⟩ := exists_over_fixed (k := k) (R := CT k) (PermU k) (x.comp (eB k))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_ne_top Q hQ.ne_top)
  haveI : Algebra.FiniteType k (C1 k) := fnAway_finiteType qY_ne qY_surj
  obtain ⟨y, hy⟩ := exists_point_of_isMaximal (k := k) M
  obtain ⟨p, rfl⟩ := fnAway_exists_pt qY_ne qY_surj y
  refine ⟨p, point_ext fun b hb => ?_⟩
  obtain ⟨b, rfl⟩ := eB_surjective b
  have h2 := hle (Ideal.mem_map_of_mem _ (hQx b hb))
  rw [← hy] at h2
  exact h2

end CharZero
end CubicGIT
