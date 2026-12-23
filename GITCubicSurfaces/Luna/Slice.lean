import GITCubicSurfaces.Luna.Fibre
import GITCubicSurfaces.Luna.Average
import GITCubicSurfaces.Slice.Orbits
import GITCubicSurfaces.Slice.Singular

/-!
# Theorem C: the étale slice

Blueprint M8.6 to M8.8, article Thm. `explicitslice`.

Conventions. `D : ChartData k` is an invariant `I` of degree `d > 0` with `I(f₀) ≠ 0`. The chart `D₊(I)` of
`Mbar` has ring `chartRing D.d D.I`, and its preimage `X` in `ℙ V^ss` has ring `D.ringA`: the functions
`P / Iⁿ`. For an invariant `θ` on `W`, `W° = {θ ≠ 0}`, the quotient `W° // H` has ring
`Localization.Away θ` over `invAlg k = k[W]^H`, and `Γ ×^H W°` has ring `ringB θ`: the functions on
`GL₄ × W°` which are constant on the orbits of `kˣ × H`.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix CategoryTheory
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

lemma constantCoeff_eq_eval {ι : Type*} (p : MvPolynomial ι k) : constantCoeff p = eval 0 p := by
  rw [← MvPolynomial.aeval_eq_eval]; simp

lemma invEval_algebraMap (θ : invAlg k) (s : Fin 3 ⊕ Fin 3 → k) (h : eval s θ.1 ≠ 0) (R : invAlg k) :
    invEval θ s h (algebraMap _ _ R) = eval s R.1 := IsLocalization.Away.lift_eq θ _ R

/-- Étale maps are stable under base change. -/
lemma etale_of_isPushout {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    {f : R →+* R'} {g : R →+* S} {g' : R' →+* S'} {f' : S →+* S'}
    (h : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom g') (CommRingCat.ofHom f'))
    (hg : IsEtaleHom g) : IsEtaleHom g' := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := g'.toAlgebra
  letI := f'.toAlgebra
  letI := (g'.comp f).toAlgebra
  haveI : IsScalarTower R R' S' := .of_algebraMap_eq' rfl
  haveI : IsScalarTower R S S' := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  haveI : Algebra.IsPushout R R' S S' := CommRingCat.isPushout_iff_isPushout.mp h
  haveI : Algebra.IsPushout R S R' S' := Algebra.IsPushout.symm inferInstance
  haveI : Algebra.Etale R S := hg
  exact RingHom.Etale.isStableUnderBaseChange R S R' S' hg

variable [CharZero k] [IsAlgClosed k]

namespace Nbhd
variable {D : ChartData k} (N : Nbhd D)

lemma jΘ_pt (t : Localization.Away N.Θ) (p : Yp N.Θ.1) : (N.jΘ t).1 p = invEval N.Θ p.1.2 p.2.2 t := by
  have : (evPt (ringB N.Θ.1) p).toRingHom.comp N.jΘ = invEval N.Θ p.1.2 p.2.2 :=
    IsLocalization.ringHom_ext (.powers N.Θ) (RingHom.ext fun R => by
      refine (N.jΘ_apply R p).trans (Eq.symm ?_)
      exact invEval_algebraMap N.Θ _ p.2.2 R)
  exact DFunLike.congr_fun this t

/-- `𝒪(W° // H)` is the ring of `SL₄`-invariants of `𝒪(Γ ×^H W°)`. -/
lemma jΘ_invariants : Function.Injective N.jΘ ∧
    ∀ b : ringB N.Θ.1, (∀ g : SL(4, k), g • b = b) ↔ ∃ t, N.jΘ t = b := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨⟨R, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers N.Θ) t
    have h1 : N.jΘ (algebraMap _ _ R) = 0 := by rw [← h, map_mul, ht, zero_mul]
    have h2 : N.Θ * R = 0 := by
      refine (jB_eq N.Θ.2 R 0 ?_).trans (mul_zero _)
      refine Subtype.ext (Subtype.ext (_root_.funext fun p => ?_))
      change eval p.1.2 R.1 = eval p.1.2 (0 : MvPolynomial (Fin 3 ⊕ Fin 3) k)
      rw [← N.jΘ_apply, h1, map_zero]; rfl
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away N.Θ) N.Θ)
    have h3 : algebraMap _ (Localization.Away N.Θ) R = 0 := by
      have := congrArg (algebraMap _ (Localization.Away N.Θ)) h2
      rw [map_mul, map_zero] at this
      exact hu.mul_right_eq_zero.mp this
    rw [h3] at h
    exact (IsLocalization.map_units (Localization.Away N.Θ) (⟨_, n, rfl⟩ : Submonoid.powers N.Θ)).mul_left_eq_zero.mp h
  · intro b
    constructor
    · intro hb
      obtain ⟨n, Q, h⟩ := BG_exists N.Θ.2 ⟨b, hb⟩
      refine ⟨IsLocalization.mk' _ Q (⟨N.Θ ^ n, n, rfl⟩ : Submonoid.powers N.Θ), Subtype.ext (_root_.funext fun p => ?_)⟩
      have h1 : b.1 p * eval p.1.2 N.Θ.1 ^ n = eval p.1.2 Q.1 := congrFun (congrArg (fun a => a.1.1) h) p
      have h2 := congrArg (fun x => (N.jΘ x).1 p)
        (IsLocalization.mk'_spec (Localization.Away N.Θ) Q (⟨N.Θ ^ n, n, rfl⟩ : Submonoid.powers N.Θ))
      simp only [map_mul, map_pow] at h2
      change (N.jΘ _).1 p * (N.jΘ (algebraMap _ _ N.Θ)).1 p ^ n = _ at h2
      rw [N.jΘ_apply, N.jΘ_apply, ← h1] at h2
      exact mul_right_cancel₀ (pow_ne_zero n p.2.2) h2
    · rintro ⟨t, rfl⟩ g
      refine Subtype.ext (_root_.funext fun p => ?_)
      change (N.jΘ t).1 (g⁻¹ • p) = (N.jΘ t).1 p
      rw [jΘ_pt, jΘ_pt]; rfl

/-- Points `(g, s)`, `(g', s')` of `GL₄ × W°` with `[g · F_s] = [g' · F_{s'}]` and the same invariants. -/
lemma rel_of {g g' : Matrix (Fin 4) (Fin 4) k} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {s s' : Fin 3 ⊕ Fin 3 → k}
    (hs : eval s N.Θ.1 ≠ 0) (hs' : eval s' N.Θ.1 ≠ 0) {c : k} (hc : c ≠ 0)
    (h1 : glAct g (sliceAt s) = c • glAct g' (sliceAt s')) (h2 : ∀ Q : invAlg k, eval s Q.1 = eval s' Q.1) :
    Rel (g, s) (g', s') :=
  rel_of_eq (N.pt_unique (p := ⟨(g, s), hg, N.ne₁ hs⟩) (p' := ⟨(g', s'), hg', N.ne₁ hs'⟩) (N.ne₂ hs) hc h1 h2)

/-- **Thm. `explicitslice` (c)**, stabilizers. -/
lemma stabilizer {s : Fin 3 ⊕ Fin 3 → k} (hs : eval s N.Θ.1 ≠ 0) (g : Matrix (Fin 4) (Fin 4) k)
    (hg : IsUnit g.det) : (∃ c : k, c ≠ 0 ∧ subst g (sliceAt s).1 = C c * (sliceAt s).1) ↔
      ∃ (e : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), e ≠ 0 ∧ ∏ i, a i = 1 ∧
        sliceAct σ a s = s ∧ g = e • hMat σ a := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 : glAct g (sliceAt s) = c • glAct 1 (sliceAt s) := by
      rw [glAct_one]; exact Subtype.ext (h.trans (C_mul' ..))
    obtain ⟨d, σ, a, hd, ha, e1, e2⟩ := N.rel_of hg.ne_zero (by simp) hs hs hc h1 (fun _ => rfl)
    exact ⟨d, σ, a, hd, ha, e2.symm, e1.trans (Matrix.one_mul _)⟩
  · rintro ⟨e, σ, a, he, ha, h1, rfl⟩
    refine ⟨e ^ 3, pow_ne_zero 3 he, ?_⟩
    have := glAct_mul_hMat 1 e σ a ha s
    rw [Matrix.one_mul, h1, glAct_one] at this
    rw [C_mul']; exact congrArg Subtype.val this

omit [CharZero k] [IsAlgClosed k] in
lemma zero_same {s : Fin 3 ⊕ Fin 3 → k}
    (h : ∀ P : MvPolynomial (Fin 3 ⊕ Fin 3) k, (∀ σ a, ∏ i, a i = 1 → eval (sliceAct σ a s) P = 0) → eval 0 P = 0)
    (Q : invAlg k) : eval s Q.1 = eval 0 Q.1 := by
  have := h (Q.1 - C (eval s Q.1)) (fun σ a ha => by rw [map_sub, eval_C, Q.2 σ a ha, sub_self])
  rw [map_sub, eval_C, sub_eq_zero] at this
  exact this.symm

/-- **Thm. `explicitslice` (c)**, closed orbits. -/
lemma closedOrbit_iff {s : Fin 3 ⊕ Fin 3 → k} (hs : eval s N.Θ.1 ≠ 0) (hss : Semistable (sliceAt s))
    (hst : Stable (sliceAt s) ↔ ∀ i, (s (.inl i), s (.inr i)) ≠ (0, 0)) :
    ClosedOrbit (sliceAt s) ↔ HClosed s := by
  by_cases h : ∀ i, (s (.inl i), s (.inr i)) ≠ (0, 0)
  · exact ⟨fun _ => ((thmC_slicestab s).1 h).1, fun _ => (hst.mpr h).1.2⟩
  · have h0 := (thmC_slicestab s).2 (by push Not at h; exact h)
    have hz : s = 0 → (ClosedOrbit (sliceAt s) ↔ HClosed s) := by
      rintro rfl
      refine ⟨fun _ s' H => ⟨1, 1, by simp, ?_⟩, fun _ => by rw [sliceAt_zero]; exact f₀_closedOrbit⟩
      rw [sliceAct_zero]
      funext x
      have := H (X x) (fun σ a _ => by rw [sliceAct_zero, eval_X]; rfl)
      rwa [eval_X] at this
    constructor
    · intro hc
      refine (hz ?_).mp hc
      obtain ⟨g, c, e⟩ := hc f₀ f₀_semistable (degenerate _ hss fun h' => h (hst.mp h'))
      -- `f₀ = c g F_s`
      have h1 : glAct 1 (sliceAt (0 : Fin 3 ⊕ Fin 3 → k)) = (c : k) • glAct g.1 (sliceAt s) := by
        rw [glAct_one, sliceAt_zero, e]; rfl
      obtain ⟨d, σ, a, -, -, -, e2⟩ := N.rel_of (g := 1) (g' := g.1) (by simp) (by rw [g.2]; exact one_ne_zero)
        N.Θ_zero hs c.ne_zero h1 (fun Q => (zero_same h0 Q).symm)
      exact e2.trans (sliceAct_zero σ a)
    · intro hc
      refine (hz ?_).mpr hc
      obtain ⟨σ, a, ha, e⟩ := hc 0 h0
      have ha' : ∀ i, a i ≠ 0 := fun i h => by
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h] at ha; exact zero_ne_one ha
      funext x
      rcases x with x | x
      · have := congrFun e (.inl (σ x))
        simp only [sliceAct, Sum.elim_inl, Equiv.symm_apply_apply] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (ha' x))
      · have := congrFun e (.inr (σ x))
        simp only [sliceAct, Sum.elim_inr, Equiv.symm_apply_apply] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (ha' x))
end Nbhd

/-- The good neighbourhood: all requirements at once. -/
lemma exists_good (D : ChartData k) {θ₀ : MvPolynomial (Fin 3 ⊕ Fin 3) k} (h : HInvariant θ₀)
    (h0 : eval 0 θ₀ ≠ 0) : ∃ (N : Nbhd D) (h : chartRing D.d D.I),
      (∀ s, eval s N.Θ.1 ≠ 0 → eval s θ₀ ≠ 0 ∧ Semistable (sliceAt s) ∧
        (Stable (sliceAt s) ↔ ∀ i, (s (.inl i), s (.inr i)) ≠ (0, 0))) ∧
      chartEval D.d D.I f₀ D.h₀ h ≠ 0 ∧ IsUnit (N.ψ h) ∧
      ∀ (f : CubicForm k) (hf : evalAt D.I f ≠ 0), chartEval D.d D.I f hf h ≠ 0 →
        ∃ (g : Matrix (Fin 4) (Fin 4) k) (s : Fin 3 ⊕ Fin 3 → k) (c : k), g.det ≠ 0 ∧ c ≠ 0 ∧
          eval s N.Θ.1 ≠ 0 ∧ f = c • glAct g (sliceAt s) := by
  obtain ⟨θ, hinv, hc, H⟩ := thmC_sing (k := k)
  have hc' : eval 0 θ ≠ 0 := by rwa [← constantCoeff_eq_eval]
  obtain ⟨N, hN⟩ := exists_nbhd D (θ₀ := θ₀ * θ) (fun σ a ha s => by rw [map_mul, map_mul, h σ a ha, hinv σ a ha])
    (by rw [map_mul]; exact mul_ne_zero h0 hc')
  obtain ⟨N', x, h1, h2, h3, h4, h5⟩ := N.exists_onto
  refine ⟨N', x, fun s hs => ?_, h3, h4, h5⟩
  have h6 := hN s (N.ne₁ (h1 s hs))
  rw [map_mul] at h6
  have h7 : eval (Sum.elim (fun i => s (.inl i)) (fun i => s (.inr i))) θ ≠ 0 := by
    have : Sum.elim (fun i => s (.inl i)) (fun i => s (.inr i)) = s := by funext x; rcases x with x | x <;> rfl
    rw [this]; exact right_ne_zero_of_mul h6
  obtain ⟨-, -, -, hss, hst⟩ := H _ _ h7
  exact ⟨left_ne_zero_of_mul h6, hss, hst⟩

/-- **Theorem C, étale slice** (article Thm. `explicitslice`). For every `H`-stable open neighbourhood
`openSet E` of `0` in `W` there is an invariant `θ` with `θ(0) ≠ 0` such that `W° = {θ ≠ 0}` is contained in it,
all `F_s` with `s ∈ W°` are semistable and lie over the chart. Being of this form, `W°` is affine and
`H`-saturated. Moreover:

(a) `ψ`, the map `s̄ : W° // H → Mbar` on rings, is étale. It is determined by its values at points.
`s̄(0) = o`, because `F_0 = f₀`; see `explicitslice_base`.

(b) `Φ`, the map `Γ ×^H W° → X`, `[g, s] ↦ [g · F_s]` on rings, is strongly étale: `ψ` is étale, the square
is a pushout, and the rings of `X // Γ` and `W° // H` are the rings of invariants. Its image is the preimage
of the open neighbourhood `U = {h ≠ 0}` of `o`.

(c) For `s ∈ W°` the stabilizer of `[F_s]` in `PGL₄` is the stabilizer of `s` in `H`, and the orbit of
`[F_s]` is closed in `ℙ V^ss` iff the orbit `H · s` is closed in `W`. -/
theorem explicitslice (D : ChartData k) (E : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k))
    (h0 : (0 : Fin 3 ⊕ Fin 3 → k) ∈ openSet E)
    (hH : ∀ σ a, ∏ i, a i = 1 → ∀ s ∈ openSet E, sliceAct σ a s ∈ openSet E) :
    ∃ θ : invAlg k, eval 0 θ.1 ≠ 0 ∧ (∀ s, eval s θ.1 ≠ 0 → s ∈ openSet E ∧ Semistable (sliceAt s)) ∧
      ∃ hne : ∀ s, eval s θ.1 ≠ 0 → evalAt D.I (sliceAt s) ≠ 0,
      ∃ (ψ : chartRing D.d D.I →+* Localization.Away θ) (incl : chartRing D.d D.I →+* D.ringA)
        (Φ : D.ringA →+* ringB θ.1) (j : Localization.Away θ →+* ringB θ.1),
      -- the maps, on points
      (∀ s (hs : eval s θ.1 ≠ 0), (invEval θ s hs).comp ψ = chartEval D.d D.I (sliceAt s) (hne s hs)) ∧
      (∀ x (f : D.XI), (incl x).1 f = chartEval D.d D.I f.1 f.2 x) ∧
      (∀ (F : D.ringA) (p : Yp θ.1) (hp : evalAt D.I (glAct p.1.1 (sliceAt p.1.2)) ≠ 0), (Φ F).1 p = F.1 ⟨glAct p.1.1 (sliceAt p.1.2), hp⟩) ∧
      (∀ t (p : Yp θ.1), (j t).1 p = invEval θ p.1.2 p.2.2 t) ∧
      -- (a)
      IsEtaleHom (A := chartRing D.d D.I) (B := Localization.Away θ) ψ ∧
      -- (b)
      (IsPushout (CommRingCat.ofHom incl)
        (CommRingCat.ofHom (R := chartRing D.d D.I) (S := Localization.Away θ) ψ)
        (CommRingCat.ofHom Φ) (CommRingCat.ofHom (R := Localization.Away θ) (S := ringB θ.1) j) ∧
        (Function.Injective incl ∧ ∀ a : D.ringA, (∀ g : SL(4, k), g • a = a) ↔ ∃ x, incl x = a) ∧
        (Function.Injective j ∧ ∀ b : ringB θ.1, (∀ g : SL(4, k), g • b = b) ↔ ∃ t, j t = b) ∧
        IsEtaleHom Φ ∧
        ∃ h : chartRing D.d D.I, chartEval D.d D.I f₀ D.h₀ h ≠ 0 ∧
          (∀ s (hs : eval s θ.1 ≠ 0), chartEval D.d D.I (sliceAt s) (hne s hs) h ≠ 0) ∧
          ∀ (f : CubicForm k) (hf : evalAt D.I f ≠ 0), chartEval D.d D.I f hf h ≠ 0 →
            ∃ (g : Matrix (Fin 4) (Fin 4) k) (s : Fin 3 ⊕ Fin 3 → k) (c : k), g.det ≠ 0 ∧ c ≠ 0 ∧
              eval s θ.1 ≠ 0 ∧ f = c • glAct g (sliceAt s)) ∧
      -- (c)
      ∀ s, eval s θ.1 ≠ 0 →
        (∀ g : Matrix (Fin 4) (Fin 4) k, IsUnit g.det →
          ((∃ c : k, c ≠ 0 ∧ subst g (sliceAt s).1 = C c * (sliceAt s).1) ↔
            ∃ (e : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), e ≠ 0 ∧ ∏ i, a i = 1 ∧
              sliceAct σ a s = s ∧ g = e • hMat σ a)) ∧
        (ClosedOrbit (sliceAt s) ↔ HClosed s) := by
  obtain ⟨θ₀, hinv, h00, hθ₀⟩ := exists_inv_nbhd E h0 hH
  obtain ⟨N, h, hgood, h1, h2, h3⟩ := exists_good D hinv h00
  refine ⟨N.Θ, N.Θ_zero, fun s hs => ⟨hθ₀ s (hgood s hs).1, (hgood s hs).2.1⟩, fun s hs => N.I_ne hs,
    N.ψ, (FixedPoints.subalgebra k D.ringA SL(4, k)).val.toRingHom.comp (κ D), N.Φ.toRingHom, N.jΘ,
    fun s hs => N.ψ_eval hs, fun _ _ => rfl, fun _ _ _ => rfl, N.jΘ_pt, N.ψ_etale,
    ⟨N.isPushout, ⟨fun x y e => (κ_bijective D).1 (Subtype.ext e), fun a => ⟨fun ha => ?_, ?_⟩⟩, N.jΘ_invariants,
      etale_of_isPushout N.isPushout N.ψ_etale, h, h1, fun s hs => ?_, h3⟩,
    fun s hs => ⟨N.stabilizer hs, N.closedOrbit_iff hs (hgood s hs).2.1 (hgood s hs).2.2⟩⟩
  · obtain ⟨x, hx⟩ := (κ_bijective D).2 ⟨a, ha⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, rfl⟩ g
    exact (κ D x).2 g
  · rw [← DFunLike.congr_fun (N.ψ_eval hs) h]
    exact (h2.map (invEval N.Θ s hs)).ne_zero

/-- Thm. `explicitslice` (a) and (c), in the chart `D₊(I)` of `Mbar`. The map `ψ` is `s̄` on rings,
pinned down by its values at points. -/
theorem thmC_slice_ac (d : ℕ) (hd : 0 < d) (I : MvPolynomial Mon3 k)
    (hI : I.IsHomogeneous d) (hinv : IsInvariant I) (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    ∃ θ : invAlg k, constantCoeff θ.1 ≠ 0 ∧
      ∃ hne : ∀ s, eval s θ.1 ≠ 0 → evalAt I (sliceAt s) ≠ 0,
      (∃ ψ : chartRing d I →+* Localization.Away θ, IsEtaleHom (A := chartRing d I) (B := Localization.Away θ) ψ ∧
        ∀ s (hs : eval s θ.1 ≠ 0), (invEval θ s hs).comp ψ = chartEval d I (sliceAt s) (hne s hs)) ∧
      ∀ s, eval s θ.1 ≠ 0 →
        (∀ g : Matrix (Fin 4) (Fin 4) k, IsUnit g.det →
          ((∃ c : k, c ≠ 0 ∧ subst g (sliceAt s).1 = C c * (sliceAt s).1) ↔
            ∃ (e : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k), e ≠ 0 ∧ ∏ i, a i = 1 ∧
              sliceAct σ a s = s ∧ g = e • hMat σ a)) ∧
        (ClosedOrbit (sliceAt s) ↔ HClosed s) := by
  obtain ⟨θ, h1, -, hne, ψ, -, -, -, h2, -, -, -, h3, -, h4⟩ := explicitslice ⟨d, hd, I, hI, hinv, h⟩ {1}
    ⟨1, rfl, by simp⟩ (fun _ _ _ _ _ => ⟨1, rfl, by simp⟩)
  exact ⟨θ, by rwa [constantCoeff_eq_eval], hne, ⟨ψ, h3, h2⟩, h4⟩

end CubicGIT
