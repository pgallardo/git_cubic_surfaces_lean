import GITCubicSurfaces.Luna.Nbhd
import GITCubicSurfaces.Slice.Invariants

/-!
# The image of the étale map, and the fibre square over it

Blueprint M8.8, the parts used for Thm. `explicitslice` (b).
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix CategoryTheory
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- An étale map is open: near the image of a prime all primes are in the image. -/
lemma etale_open {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Etale)
    (p : Ideal S) [hp : p.IsPrime] : ∃ h : R, f h ∉ p ∧ ∀ q : Ideal R, q.IsPrime → h ∉ q →
      ∃ p' : Ideal S, p'.IsPrime ∧ p'.comap f = q := by
  letI := f.toAlgebra
  haveI : Algebra.Etale R S := hf
  haveI : Algebra.HasGoingDown R S := .of_flat
  have ho : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R S))) :=
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R) (S := S)).isOpen_range
  obtain ⟨_, ⟨h, rfl⟩, h1, h2⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_range_self (⟨p, hp⟩ : PrimeSpectrum S)) ho
  refine ⟨h, h1, fun q hq hhq => ?_⟩
  obtain ⟨p', hp'⟩ := h2 (show (⟨q, hq⟩ : PrimeSpectrum R) ∈ _ from hhq)
  exact ⟨p'.asIdeal, p'.isPrime, congrArg PrimeSpectrum.asIdeal hp'⟩

lemma dvd_aux {M : Type u} [CommRing M] (a b c q : M) (n : ℕ) (h : c * b ^ n = q) : c ∣ a * q :=
  ⟨a * b ^ n, by rw [← h]; ring⟩

lemma loc_finiteType {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (t : R) :
    Algebra.FiniteType k (Localization.Away t) := by
  haveI : Algebra.FiniteType R (Localization.Away t) := IsLocalization.finiteType_of_monoid_fg (.powers t) _
  exact .trans (S := R) inferInstance inferInstance

lemma etale_open_loc {R R' : Type u} [CommRing R] [CommRing R'] (t : R') (f : R →+* Localization.Away t)
    (hf : IsEtaleHom f) (w : Localization.Away t →+* k) : ∃ h : R, w (f h) ≠ 0 ∧ ∀ q : Ideal R, q.IsPrime → h ∉ q →
      ∃ p' : Ideal (Localization.Away t), p'.IsPrime ∧ p'.comap f = q :=
  etale_open f hf (RingHom.ker w) (hp := RingHom.ker_isPrime w)

lemma exists_point_loc [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (t : R)
    (p : Ideal (Localization.Away t)) (hp : p.IsPrime) :
    ∃ w : Localization.Away t →ₐ[k] k, ∀ x ∈ p, w x = 0 := by
  haveI := loc_finiteType (k := k) t
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal p hp.ne_top
  obtain ⟨w, hw⟩ := exists_point_of_isMaximal (k := k) m
  exact ⟨w, fun x hx => by have := hle hx; rw [← hw] at this; exact this⟩

variable [CharZero k] [IsAlgClosed k]

instance invAlg_finiteType : Algebra.FiniteType k (invAlg k) := by
  have : invAlg k = Algebra.adjoin k (Set.range (invGen k)) := by
    ext P; exact thmC_invariants.2 P
  rw [← Subalgebra.fg_iff_finiteType, this]
  exact ⟨(Set.finite_range (invGen k)).toFinset, by rw [Set.Finite.coe_toFinset]⟩

/-- The value of a constant. -/
lemma chartEval_algebraMap {d : ℕ} {I : MvPolynomial Mon3 k} {f : CubicForm k} (hI : evalAt I f ≠ 0) (r : k) :
    chartEval d I f hI (algebraMap k _ r) = r := by
  have := chartEval_eq hI (algebraMap k (chartRing d I) r) (n := 0) (P := C r) (by
    rw [pow_zero, mul_one]
    exact IsScalarTower.algebraMap_apply k (MvPolynomial Mon3 k) (Localization.Away I) r)
  rw [pow_zero, mul_one] at this
  rw [this]; exact eval_C _

namespace Nbhd
variable {D : ChartData k} (N : Nbhd D)

lemma eT_const (r : k) : N.eT (algebraMap _ _ (algebraMap k (FixedPoints.subalgebra k (ringB N.S.θ) SL(4, k)) r)) =
    algebraMap (invAlg k) _ (algebraMap k (invAlg k) r) := by
  rw [← N.eT_apply, AlgHom.commutes]

lemma κ_const (r : k) : κ D (algebraMap k _ r) = algebraMap k _ r :=
  Subtype.ext (Subtype.ext (_root_.funext fun f => chartEval_algebraMap f.2 r))

lemma ψ_const (r : k) : N.ψ (algebraMap k _ r) = algebraMap (invAlg k) _ (algebraMap k (invAlg k) r) := by
  rw [ψ_apply, κ_const, AlgHom.commutes, eT_const]

/-- A point of `W° // H` which kills the ideal of the point `f` of the chart lies over it. -/
lemma point_over {f : CubicForm k} (hf : evalAt D.I f ≠ 0) (w : Localization.Away N.Θ →ₐ[k] k)
    (h : ∀ x, chartEval D.d D.I f hf x = 0 → w (N.ψ x) = 0) (x : chartRing D.d D.I) :
    w (N.ψ x) = chartEval D.d D.I f hf x := by
  have hwc : ∀ r, w (algebraMap (invAlg k) _ (algebraMap k (invAlg k) r)) = r := fun r => by
    rw [← IsScalarTower.algebraMap_apply]; exact w.commutes r
  have h3 := h (x - algebraMap k _ (chartEval D.d D.I f hf x)) (by
    rw [RingHom.map_sub, chartEval_algebraMap, sub_self])
  have h4 : N.ψ x = N.ψ (x - algebraMap k _ (chartEval D.d D.I f hf x)) +
      N.ψ (algebraMap k _ (chartEval D.d D.I f hf x)) := by rw [← RingHom.map_add, sub_add_cancel]
  rw [h4, map_add, h3, zero_add, ψ_const, hwc]

/-- A point of `W° // H` over the point `f` of the chart is the class of `s` with `f = c g · F_s`. -/
lemma exists_of_point {f : CubicForm k} (hf : evalAt D.I f ≠ 0) (w : Localization.Away N.Θ →ₐ[k] k)
    (h1 : ∀ x, w (N.ψ x) = chartEval D.d D.I f hf x) :
    ∃ (g : Matrix (Fin 4) (Fin 4) k) (s : Fin 3 ⊕ Fin 3 → k) (c : k), g.det ≠ 0 ∧ c ≠ 0 ∧
      eval s N.Θ.1 ≠ 0 ∧ f = c • glAct g (sliceAt s) ∧
      ∀ (R : invAlg k), eval s R.1 = w (algebraMap _ _ R) := by
  have hwc : ∀ r, w (algebraMap (invAlg k) _ (algebraMap k (invAlg k) r)) = r := fun r => by
    rw [← IsScalarTower.algebraMap_apply]; exact w.commutes r
  let w' : FixedPoints.subalgebra k (ringB N.S.θ) SL(4, k) →ₐ[k] k :=
    { (w.toRingHom.comp N.eT.toRingHom).comp (algebraMap _ _) with
      commutes' := fun r => (congrArg w (N.eT_const r)).trans (hwc r) }
  have hw' : ∀ F, w' F = w (N.eT (algebraMap _ _ F)) := fun _ => rfl
  have hθ' : w' N.θ' ≠ 0 := by
    rw [hw']
    exact (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away N.θ') N.θ').map N.eT).map w).ne_zero
  obtain ⟨z, hz1, hz2⟩ := N.sq.exists_pt (evPt D.ringA ⟨f, hf⟩) w' hθ' (fun a => by
    obtain ⟨x, rfl⟩ := (κ_bijective D).2 a
    exact (h1 x).symm)
  obtain ⟨q, rfl⟩ := ringB_exists_pt N.S.hinv z
  obtain ⟨c, hc, hfc⟩ := ringA_sep (D := D) (f := ⟨f, hf⟩) (f' := N.S.xp q) (fun a => (hz1 a).symm)
  have hP : eval q.1.2 N.P.1 ≠ 0 := (N.θ'_pt q).mp (by
    have := hz2 N.θ'
    rw [evPt_apply] at this
    rw [this]; exact hθ')
  have hs : eval q.1.2 N.Θ.1 ≠ 0 := by
    have : eval q.1.2 N.Θ.1 = eval q.1.2 N.S.θ * eval q.1.2 N.P.1 := map_mul _ _ _
    rw [this]; exact mul_ne_zero q.2.2 hP
  refine ⟨q.1.1, q.1.2, c, q.2.1, hc, hs, hfc, fun R => ?_⟩
  rw [← N.eT_apply, ← hw', ← hz2]; rfl

/-- The same for a prime ideal over the point `f`. -/
lemma exists_of_mem {f : CubicForm k} (hf : evalAt D.I f ≠ 0) (p : Ideal (Localization.Away N.Θ))
    (hp : p.IsPrime) (e : p.comap N.ψ = RingHom.ker (chartEval D.d D.I f hf)) :
    ∃ (g : Matrix (Fin 4) (Fin 4) k) (s : Fin 3 ⊕ Fin 3 → k) (c : k), g.det ≠ 0 ∧ c ≠ 0 ∧
      eval s N.Θ.1 ≠ 0 ∧ f = c • glAct g (sliceAt s) ∧
      ∀ x (hs : eval s N.Θ.1 ≠ 0), invEval N.Θ s hs (N.ψ x) = chartEval D.d D.I f hf x := by
  obtain ⟨w, hw⟩ := exists_point_loc (k := k) N.Θ p hp
  have h1 := N.point_over hf w fun x hx => hw _ (show x ∈ p.comap N.ψ by rw [e]; exact hx)
  obtain ⟨g, s, c, hg, hc, hs, hfc, hR⟩ := N.exists_of_point hf w h1
  refine ⟨g, s, c, hg, hc, hs, hfc, fun x hs => ?_⟩
  have : invEval N.Θ s hs = w.toRingHom := IsLocalization.ringHom_ext (.powers N.Θ) (RingHom.ext fun R => by
    have h2 : invEval N.Θ s hs (algebraMap _ _ R) = eval s R.1 := IsLocalization.Away.lift_eq N.Θ _ R
    exact h2.trans (hR R))
  rw [this]; exact h1 x

lemma isUnit_of_dvd (F : FixedPoints.subalgebra k (ringB N.S.θ) SL(4, k)) (h : F ∣ N.θ') :
    IsUnit (N.eT (algebraMap _ _ F)) := by
  obtain ⟨G, h⟩ := h
  have u1 : IsUnit (N.eT (algebraMap _ _ N.θ')) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away N.θ') N.θ').map N.eT
  have e : N.eT (algebraMap _ _ N.θ') = N.eT (algebraMap _ _ F) * N.eT (algebraMap _ _ G) := by
    rw [← map_mul, ← map_mul, ← h]
  rw [e] at u1
  exact isUnit_of_mul_isUnit_left u1

/-- After shrinking, the image of `W°` is a principal open subset of the chart. -/
lemma exists_onto : ∃ (N' : Nbhd D) (h : chartRing D.d D.I), (∀ s, eval s N'.Θ.1 ≠ 0 → eval s N.Θ.1 ≠ 0) ∧
    N'.S = N.S ∧ chartEval D.d D.I f₀ D.h₀ h ≠ 0 ∧ IsUnit (N'.ψ h) ∧
    ∀ (f : CubicForm k) (hf : evalAt D.I f ≠ 0), chartEval D.d D.I f hf h ≠ 0 →
      ∃ (g : Matrix (Fin 4) (Fin 4) k) (s : Fin 3 ⊕ Fin 3 → k) (c : k), g.det ≠ 0 ∧ c ≠ 0 ∧
        eval s N'.Θ.1 ≠ 0 ∧ f = c • glAct g (sliceAt s) := by
  have h00 : ∀ x, invEval N.Θ 0 N.Θ_zero (N.ψ x) = chartEval D.d D.I f₀ D.h₀ x := by
    intro x
    have h1 := DFunLike.congr_fun (N.ψ_eval N.Θ_zero) x
    refine Eq.trans h1 ?_
    have : ∀ {f f' : CubicForm k} (h : evalAt D.I f ≠ 0) (h' : evalAt D.I f' ≠ 0), f = f' →
        chartEval D.d D.I f h x = chartEval D.d D.I f' h' x := by rintro f _ h h' rfl; rfl
    exact this _ _ sliceAt_zero
  obtain ⟨h, h1, h2⟩ := etale_open_loc N.Θ N.ψ N.ψ_etale (invEval N.Θ 0 N.Θ_zero)
  have h0 : chartEval D.d D.I f₀ D.h₀ h ≠ 0 := by rw [← h00]; exact h1
  obtain ⟨n, Q, hQ⟩ := BG_exists N.S.hinv (invMap (phi N.S) (phi_smul N.S) (κ D h))
  have hv : ∀ s (hs : eval s N.S.θ ≠ 0), chartEval D.d D.I (N.S.xp (ptY s hs)).1 (N.S.xp (ptY s hs)).2 h *
      eval s N.S.θ ^ n = eval s Q.1 := fun s hs => congrFun (congrArg (fun a => a.1.1) hQ) (ptY s hs)
  have hce : ∀ {f f' : CubicForm k} (h1 : evalAt D.I f ≠ 0) (h' : evalAt D.I f' ≠ 0), f = f' →
      chartEval D.d D.I f h1 h = chartEval D.d D.I f' h' h := by rintro f _ h h' rfl; rfl
  have hQ0 : eval 0 Q.1 ≠ 0 := by
    rw [← hv 0 N.S.h0, hce _ D.h₀ ((N.xp_pt _).trans sliceAt_zero)]
    exact mul_ne_zero h0 (pow_ne_zero n N.S.h0)
  have hmul : ∀ s, eval s (N.shrink Q hQ0).Θ.1 = eval s N.Θ.1 * eval s Q.1 := fun s => by
    change eval s (N.S.θ * (N.P.1 * Q.1)) = eval s (N.S.θ * N.P.1) * eval s Q.1
    simp only [map_mul]; ring
  refine ⟨N.shrink Q hQ0, h, fun s hs => ?_, rfl, h0, ?_, fun f hf hh => ?_⟩
  · rw [hmul] at hs; exact left_ne_zero_of_mul hs
  · refine (N.shrink Q hQ0).isUnit_of_dvd (invMap (phi N.S) (phi_smul N.S) (κ D h)) ?_
    exact dvd_aux N.θ' _ _ _ n hQ
  · obtain ⟨p, hp, e⟩ := h2 (RingHom.ker (chartEval D.d D.I f hf)) (RingHom.ker_isPrime _) hh
    obtain ⟨g, s, c, hg, hc, hs, hf', hx⟩ := N.exists_of_mem hf p hp e
    refine ⟨g, s, c, hg, hc, ?_, hf'⟩
    rw [hmul]
    refine mul_ne_zero hs ?_
    have h3 := (hx h hs).symm.trans (DFunLike.congr_fun (N.ψ_eval hs) h)
    rw [← hv s (N.ne₁ hs), hce _ (N.I_ne hs) (N.xp_pt _), ← h3]
    exact mul_ne_zero hh (pow_ne_zero n (N.ne₁ hs))
end Nbhd

end CubicGIT
