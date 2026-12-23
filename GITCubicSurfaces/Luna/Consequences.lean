import GITCubicSurfaces.Luna.Disc

/-!
# Consequences of the statements of Theorem C, written out

These facts were found by the independent audit `notes/m8-statement-audit.md` to be implied by
`explicitslice` and `thmC_disc_preimage` without being clauses of them. The proofs are the auditor's.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix CategoryTheory
open scoped MatrixGroups
namespace CubicGIT
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- The two models of `Mbar` near `o` have the same points: two forms in the chart have the same values on
`chartRing` iff they are `GITEquiv`. -/
theorem chart_iff_git (D : ChartData k) (f f' : CubicForm k) (hf : evalAt D.I f ≠ 0) (hf' : evalAt D.I f' ≠ 0) :
    (∀ x, chartEval D.d D.I f hf x = chartEval D.d D.I f' hf' x) ↔ GITEquiv f f' := by
  constructor
  · intro H e P hP hinv
    let x : Localization.Away D.I := IsLocalization.mk' _ (P ^ D.d) (⟨D.I ^ e, e, rfl⟩ : Submonoid.powers D.I)
    have hx : x * algebraMap _ _ D.I ^ e = algebraMap _ _ (P ^ D.d) := by
      rw [← map_pow]; exact IsLocalization.mk'_spec _ _ (⟨D.I ^ e, e, rfl⟩ : Submonoid.powers D.I)
    have hmem : x ∈ chartRing D.d D.I := Algebra.subset_adjoin ⟨e, P ^ D.d, hP.pow D.d, fun g f => by
      have := hinv g f; simp only [evalAt] at this ⊢; rw [map_pow, map_pow, this], hx⟩
    have h1 := chartEval_eq hf ⟨x, hmem⟩ hx
    have h2 := chartEval_eq hf' ⟨x, hmem⟩ hx
    rw [H] at h1
    have e1 : ∀ f, evalAt (P ^ D.d) f = evalAt P f ^ D.d := fun f => map_pow _ _ _
    rw [e1] at h1 h2
    have hd := D.hd.ne'
    rw [← pow_eq_zero_iff hd, ← h1, ← pow_eq_zero_iff (a := evalAt P f') hd, ← h2]
    simp [hf, hf']
  · intro H x
    obtain ⟨n, P, hP, hinv, h⟩ := chartRing_exists D.hI D.hinv x
    have h1 := chartEval_eq hf x h
    have h2 := chartEval_eq hf' x h
    set c := chartEval D.d D.I f hf x
    have hQ : ∀ f, evalAt (P - C c * D.I ^ n) f = evalAt P f - c * evalAt D.I f ^ n := fun f => by
      simp [evalAt]
    have := (H (n * D.d) (P - C c * D.I ^ n) (hP.sub (by
      have := (isHomogeneous_C Mon3 c).mul (D.hI.pow n)
      rwa [zero_add, mul_comm D.d n] at this)) (fun g f => by rw [hQ, hQ, hinv, D.hinv])).mp (by rw [hQ, ← h1, sub_self])
    rw [hQ, ← h2, ← sub_mul] at this
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero n hf'))).symm

/-- A function on `Γ ×^H W°` without zeros is a unit. -/
theorem ringB_unit (θ : invAlg k) (b : ringB θ.1) (hb : ∀ p, b.1 p ≠ 0) : IsUnit b := by
  haveI : Algebra.FiniteType k (ringB θ.1) := by
    letI := (ρB θ.1).toRingHom.toAlgebra
    haveI := isLocalization_ρB θ.2
    haveI : IsScalarTower k (B1 k) (ringB θ.1) := .of_algebraMap_eq fun r => ((ρB θ.1).commutes r).symm
    haveI : Algebra.FiniteType (B1 k) (ringB θ.1) := IsLocalization.finiteType_of_monoid_fg (.powers (θB θ.2)) _
    exact .trans (S := B1 k) inferInstance inferInstance
  by_contra hu
  obtain ⟨m, hm, hbm⟩ := exists_max_ideal_of_mem_nonunits hu
  obtain ⟨x, hx⟩ := exists_point_of_isMaximal (k := k) m
  obtain ⟨p, rfl⟩ := ringB_exists_pt θ.2 x
  rw [← hx] at hbm
  exact hb p hbm

/-- `ψ h` is a unit, so `W° // H → Mbar` and `Y → X` factor
through `U = {h ≠ 0}` and `π⁻¹(U)`; `s̄(0) = o`. -/
theorem explicitslice_base (D : ChartData k) (E : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k)) (h0 : (0 : Fin 3 ⊕ Fin 3 → k) ∈ openSet E)
    (hH : ∀ σ a, ∏ i, a i = 1 → ∀ s ∈ openSet E, sliceAct σ a s ∈ openSet E) :
    ∃ (θ : invAlg k) (h00 : eval 0 θ.1 ≠ 0) (ψ : chartRing D.d D.I →+* Localization.Away θ) (h : chartRing D.d D.I),
     (∀ s, eval s θ.1 ≠ 0 → s ∈ openSet E) ∧ IsEtaleHom (A := chartRing D.d D.I) (B := Localization.Away θ) ψ ∧
     (invEval θ 0 h00).comp ψ = chartEval D.d D.I f₀ D.h₀ ∧ chartEval D.d D.I f₀ D.h₀ h ≠ 0 ∧ IsUnit (ψ h) := by
  obtain ⟨θ, h1, h2, hne, ψ, incl, Φ, j, e1, e2, e3, e4, et, ⟨po, ⟨-, -⟩, ⟨ji, jr⟩, -, h, hh0, hhs, -⟩, -⟩ := explicitslice D E h0 hH
  refine ⟨θ, h1, ψ, h, fun s hs => (h2 s hs).1, et, ?_, hh0, ?_⟩
  · rw [e1]; congr 1; exact sliceAt_zero
  · have hu := ringB_unit θ (j (ψ h)) (fun p => by
      rw [e4]
      have := DFunLike.congr_fun (e1 p.1.2 p.2.2) h
      exact fun h9 => hhs _ p.2.2 (this.symm.trans h9))
    obtain ⟨b', hb'⟩ := hu.exists_right_inv
    have hinv : ∀ g : SL(4, k), g • b' = b' := fun g => by
      have h3 : g • (j (ψ h)) = j (ψ h) := (jr _).mpr ⟨_, rfl⟩ g
      have h4 := congrArg (g • ·) hb'
      simp only [smul_mul', h3, smul_one] at h4
      exact hu.mul_left_cancel (h4.trans hb'.symm)
    obtain ⟨t, rfl⟩ := (jr b').mp hinv
    exact IsUnit.of_mul_eq_one t (ji (by rw [map_mul, hb', map_one]))

/-- On `W°`, `Δ(s) = 0` iff `s̄(s)` lies in the image `𝒟`
of the set of semistable singular surfaces (not only: iff `F_s` is singular). -/
theorem thmC_disc_image (D : ChartData k) : ∃ θ : invAlg k, eval 0 θ.1 ≠ 0 ∧
     (∀ s, eval s θ.1 ≠ 0 → (eval s (discInv k).1 = 0 ↔ ∃ f, Semistable f ∧ (∃ p, SingularAt f p) ∧ GITEquiv (sliceAt s) f)) := by
  obtain ⟨θ, h1, hne, c1, ⟨ψ, -, e1, rad⟩, -⟩ := thmC_disc_preimage D.d D.hd D.I D.hI D.hinv D.h₀
  refine ⟨θ, h1, fun s hs => ⟨fun h => ⟨sliceAt s, ⟨D.d, D.I, D.hd, D.hI, D.hinv, hne s hs⟩, (c1 s hs).mpr h, fun _ _ _ _ => Iff.rfl⟩, ?_⟩⟩
  rintro ⟨f, -, hsing, hg⟩
  have hf : evalAt D.I f ≠ 0 := fun h => hne s hs ((hg D.d D.I D.hI D.hinv).mpr h)
  have hle : ((singIdeal D.d D.I).map ψ).radical ≤ RingHom.ker (invEval θ s hs) := by
    rw [(RingHom.ker_isPrime _).radical_le_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    change invEval θ s hs (ψ x) = 0
    rw [show invEval θ s hs (ψ x) = _ from DFunLike.congr_fun (e1 s hs) x, (chart_iff_git D _ f (hne s hs) hf).mpr hg x]
    exact mem_singIdeal.mp hx f hf hsing
  have := hle (rad ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _))
  exact (invEval_algebraMap θ s hs _).symm.trans this

end CubicGIT
