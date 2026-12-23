import GITCubicSurfaces.Luna.Smooth

/-!
# The locus of singular surfaces is smooth of dimension 3 at `o`

Blueprint M8.10. On `W° // H` the ideal of this locus has the same radical as the discriminant
`Δ = 64 A³ + 432 E₁ + 2916 E₂ + 19683 B²`, and `Δ` has a nonzero linear part.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix IsLocalRing
open scoped MatrixGroups

namespace CubicGIT

universe u
variable {k : Type u} [Field k]

/-- The algebra of M8.10: `J` becomes `(δ)` in the local ring, because it is radical and has the radical of `(δ)`. -/
lemma etale_disc {A R : Type u} [CommRing A] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [IsRegularRing R] (t : R) (ht : t ≠ 0) (f : A →+* Localization.Away t) (hf : IsEtaleHom f)
    (w : Localization.Away t →+* k) (hw : Function.Surjective w) (p : Ideal A) [p.IsPrime]
    (h : p = (RingHom.ker w).comap f) (J : Ideal A) (hJ : J.IsRadical) (δ : R)
    (h1 : J.map f ≤ (Ideal.span {algebraMap R (Localization.Away t) δ}).radical)
    (h2 : algebraMap R (Localization.Away t) δ ∈ (J.map f).radical)
    (τ : R →+* DualNumber k) (hτ : ∀ r, (τ r).fst = w (algebraMap _ _ r)) (hδ0 : (τ δ).fst = 0) (hδ : τ δ ≠ 0)
    (n : ℕ) (hn : ringKrullDim R = n + 1) :
    RegularQuotient (Localization.AtPrime p) (J.map (algebraMap A (Localization.AtPrime p))) n := by
  haveI : (RingHom.ker w).IsMaximal := RingHom.ker_isMaximal_of_surjective w hw
  obtain ⟨h3, h4⟩ := loc_regular (k := k) (B := Localization.Away t) t ht (RingHom.ker w)
  -- the tangent vector on the localization
  have hu : IsUnit (τ t) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by
    rw [hτ]; exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).map w)
  let τ' : Localization.Away t →+* DualNumber k := IsLocalization.Away.lift t hu
  have hτ' : ∀ r, τ' (algebraMap _ _ r) = τ r := fun r => IsLocalization.Away.lift_eq t hu r
  have hfst : (TrivSqZeroExt.fstHom k k k).toRingHom.comp τ' = w :=
    IsLocalization.ringHom_ext (.powers t) (RingHom.ext fun r =>
      (congrArg TrivSqZeroExt.fst (hτ' r)).trans (hτ r))
  have hP : ∀ b, b ∈ RingHom.ker w ↔ (τ' b).fst = 0 := fun b => by rw [RingHom.mem_ker, ← hfst]; rfl
  have hδP : algebraMap R (Localization.Away t) δ ∈ RingHom.ker w := by rw [hP, hτ', hδ0]
  have hsq := notMem_sq (RingHom.ker w) τ' hP (δ := algebraMap _ _ δ) (by rwa [hτ'])
  -- `J` stays radical
  have hrad : (J.map f).IsRadical := by
    letI := f.toAlgebra
    haveI : Algebra.Etale A (Localization.Away t) := hf
    haveI : IsReduced (A ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp hJ
    exact (Ideal.isRadical_iff_quotient_reduced _).mpr (TauCeti.isReduced_quotient_map_of_smooth A (Localization.Away t) J)
  have heq : J.map f = (Ideal.span {algebraMap R (Localization.Away t) δ}).radical :=
    le_antisymm h1 (by
      rw [hrad.radical] at h2
      have := Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem _).mpr h2)
      rwa [hrad.radical] at this)
  refine etale_quotient f hf (RingHom.ker w) p h J _ hδP hsq ?_ n (h4.trans hn)
  have hm : algebraMap _ (Localization.AtPrime (RingHom.ker w)) (algebraMap R (Localization.Away t) δ) ∈
      maximalIdeal (Localization.AtPrime (RingHom.ker w)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hδP
  rw [heq, IsLocalization.map_radical (RingHom.ker w).primeCompl, Ideal.map_span, Set.image_singleton]
  exact (TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hm hsq).isRadical.radical

/-- Near a point where `δ ≠ 0` the image of an étale map consists of images of points where `δ ≠ 0`. -/
lemma open_avoid [IsAlgClosed k] {A B : Type u} [CommRing A] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (f : A →+* B) (hf : IsEtaleHom f) (δ : B) (w : B →+* k) (hδ : w δ ≠ 0) :
    ∃ h : A, w (f h) ≠ 0 ∧ ∀ q : Ideal A, q.IsPrime → h ∉ q → ∃ w' : B →ₐ[k] k, w' δ ≠ 0 ∧ ∀ x ∈ q, w' (f x) = 0 := by
  let w₁ : Localization.Away δ →+* k := IsLocalization.Away.lift δ (isUnit_iff_ne_zero.mpr hδ)
  have hw₁ : ∀ b, w₁ (algebraMap _ _ b) = w b := fun b => IsLocalization.Away.lift_eq δ (isUnit_iff_ne_zero.mpr hδ) b
  have hloc : (algebraMap B (Localization.Away δ)).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway δ)
  obtain ⟨h, h1, h2⟩ := etale_open_loc δ ((algebraMap B (Localization.Away δ)).comp f)
    (RingHom.Etale.stableUnderComposition _ _ hf hloc) w₁
  refine ⟨h, by rw [← hw₁]; exact h1, fun q hq hh => ?_⟩
  obtain ⟨p', hp', e⟩ := h2 q hq hh
  obtain ⟨w₂, hw₂⟩ := exists_point_loc (k := k) δ p' hp'
  refine ⟨w₂.comp (IsScalarTower.toAlgHom k B _), ?_, fun x hx => ?_⟩
  · exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away δ) δ).map w₂).ne_zero
  · rw [← e] at hx; exact hw₂ _ hx

/-- Nullstellensatz for finitely generated algebras. -/
lemma mem_radical_of_points [IsAlgClosed k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (I : Ideal B) (x : B) (h : ∀ w : B →ₐ[k] k, (∀ y ∈ I, w y = 0) → w x = 0) : x ∈ I.radical := by
  haveI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.mpr fun {m} hm => ?_
  haveI := hm.2
  obtain ⟨w, hw⟩ := exists_point_of_isMaximal (k := k) m
  have : x ∈ RingHom.ker w.toRingHom := h w fun y hy => by
    have : y ∈ RingHom.ker w.toRingHom := by rw [hw]; exact hm.1 hy
    exact this
  rwa [hw] at this

variable [CharZero k] [IsAlgClosed k]

variable (k) in
/-- The discriminant `Δ₁Δ₂Δ₃` as an element of `k[W]^H`. -/
noncomputable def discInv : invAlg k :=
  let g : Fin 4 → invAlg k := fun i => ⟨invGen k i, invGen_mem i⟩
  64 * g 0 ^ 3 + 432 * g 2 + 2916 * g 3 + 19683 * g 1 ^ 2

lemma discInv_val : (discInv k).1 = ∏ i : Fin 3, (4 * X (.inr i) ^ 3 + 27 * X (.inl i) ^ 2) := by
  rw [thmC_disc]; rfl

lemma eval_discInv (s : Fin 3 ⊕ Fin 3 → k) :
    eval s (discInv k).1 = ∏ i : Fin 3, (4 * s (.inr i) ^ 3 + 27 * s (.inl i) ^ 2) := by
  rw [discInv_val, map_prod]; simp

variable (k) in
/-- The tangent vector `∂/∂E₁` at the origin of `W // H`. -/
noncomputable def tauE : invAlg k →+* DualNumber k :=
  (aeval (R := k) (![0, 0, DualNumber.eps, 0] : Fin 4 → DualNumber k)).toRingHom.comp (invEquiv k).symm.toRingEquiv.toRingHom

lemma tauE_gen (i : Fin 4) : tauE k ⟨invGen k i, invGen_mem i⟩ = (![0, 0, DualNumber.eps, 0] : Fin 4 → DualNumber k) i := by
  rw [← invEquiv_X]
  change aeval _ ((invEquiv k).symm (invEquiv k (X i))) = _
  rw [AlgEquiv.symm_apply_apply, aeval_X]

lemma tauE_fst (R : invAlg k) : (tauE k R).fst = eval 0 R.1 := by
  obtain ⟨p, rfl⟩ := (invEquiv k).surjective R
  have h : (TrivSqZeroExt.fstHom k k k).comp (aeval (R := k) (![0, 0, DualNumber.eps, 0] : Fin 4 → DualNumber k)) =
      ((aeval (R := k) (0 : Fin 3 ⊕ Fin 3 → k)).comp (invAlg k).val).comp (invEquiv k).toAlgHom := by
    ext i
    have : (invEquiv k).toAlgHom (X i) = ⟨invGen k i, invGen_mem i⟩ := invEquiv_X i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, this, aeval_X]
    fin_cases i <;> simp [invGen]
  have h2 : (tauE k (invEquiv k p)) = aeval (R := k) (![0, 0, DualNumber.eps, 0] : Fin 4 → DualNumber k) p := by
    change aeval _ ((invEquiv k).symm (invEquiv k p)) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2]
  exact (DFunLike.congr_fun h p).trans (by rw [← MvPolynomial.aeval_eq_eval]; rfl)

lemma tauE_disc : tauE k (discInv k) = 432 * DualNumber.eps := by
  simp only [discInv, map_add, map_mul, map_pow, map_ofNat, tauE_gen]
  simp

lemma tauE_disc_ne : tauE k (discInv k) ≠ 0 := by
  rw [tauE_disc]
  intro h
  have h2 : (432 : DualNumber k) = TrivSqZeroExt.inl 432 := (map_ofNat (TrivSqZeroExt.inlHom k k) 432).symm
  rw [h2] at h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

omit [CharZero k] [IsAlgClosed k] in
lemma span_aux {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] (t r q δ : R) [IsLocalization.Away t B] (x : B) (n m : ℕ)
    (h : x * algebraMap R B (t ^ n) = algebraMap R B r) (h2 : (r * t) ^ m = q * δ) :
    x ^ m ∈ Ideal.span {algebraMap R B δ} := by
  have hu : IsUnit (algebraMap R B (t ^ n * t) ^ m) := by
    rw [← map_pow, ← pow_succ, ← pow_mul, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit t).pow _
  rw [← Ideal.mul_unit_mem_iff_mem _ hu, Ideal.mem_span_singleton']
  refine ⟨algebraMap R B q, ?_⟩
  rw [← map_mul, ← h2, map_pow, ← mul_pow, map_mul, map_mul, ← h, mul_assoc]

/-- Quotients of invariants are invariant. -/
lemma inv_div {P Q Δ : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hP : HInvariant P) (hΔ : HInvariant Δ) (h0 : Δ ≠ 0)
    (h : P = Δ * Q) : HInvariant Q := by
  intro σ a ha s
  let Q' : MvPolynomial (Fin 3 ⊕ Fin 3) k := aeval (Sum.elim (fun i => C (a (σ.symm i) ^ 3) * X (.inl (σ.symm i)))
    (fun i => C (a (σ.symm i) ^ 2) * X (.inr (σ.symm i)))) Q
  have hQ' : ∀ s, eval s Q' = eval (sliceAct σ a s) Q := fun s => by
    have : (aeval (R := k) s).comp (aeval (R := k) (Sum.elim (fun i => C (a (σ.symm i) ^ 3) * X (.inl (σ.symm i)))
        (fun i => C (a (σ.symm i) ^ 2) * X (.inr (σ.symm i))) : _ → MvPolynomial (Fin 3 ⊕ Fin 3) k)) =
        aeval (sliceAct σ a s) := by
      ext x; rcases x with i | i <;> simp [sliceAct]
    exact DFunLike.congr_fun this Q
  have : Δ * Q' = Δ * Q := MvPolynomial.funext fun s => by
    have h1 := hP σ a ha s
    rw [h, map_mul, map_mul, hΔ σ a ha] at h1
    rw [map_mul, map_mul, hQ']; exact h1
  rw [← hQ', mul_left_cancel₀ h0 this]

lemma discInv_ne : (discInv k).1 ≠ 0 := fun h => tauE_disc_ne (k := k) (by
  rw [show discInv k = 0 from Subtype.ext h, map_zero])

omit [IsAlgClosed k] in
/-- Singular points move with the group. -/
lemma singular_of_glAct {g : Matrix (Fin 4) (Fin 4) k} (hg : g.det ≠ 0) {c : k} (hc : c ≠ 0) {f f' : CubicForm k}
    (e : f = c • glAct g f') (h : ∃ p, SingularAt f p) : ∃ p, SingularAt f' p := by
  obtain ⟨p, hp, h0, h1⟩ := h
  have e' : f.1 = C c * (glAct g f').1 := by rw [e, C_mul']; rfl
  refine ⟨_, singularAt_of_subst hg (h := glAct g f') rfl (p := p) ⟨hp, ?_, fun i => ?_⟩⟩
  · rw [e', map_mul, eval_C] at h0; exact (mul_eq_zero.mp h0).resolve_left hc
  · have := h1 i
    rw [e', pderiv_C_mul, map_mul, eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left hc

/-- Near `0`, `F_s` is singular iff `Δ(s) = 0`. -/
lemma exists_sing : ∃ θ : MvPolynomial (Fin 3 ⊕ Fin 3) k, HInvariant θ ∧ eval 0 θ ≠ 0 ∧
    ∀ s, eval s θ ≠ 0 → ((∃ p, SingularAt (sliceAt s) p) ↔ eval s (discInv k).1 = 0) := by
  obtain ⟨θ, hinv, hc, H⟩ := thmC_sing (k := k)
  refine ⟨θ, hinv, by rwa [← constantCoeff_eq_eval], fun s hs => ?_⟩
  obtain ⟨h1, h2, -⟩ := H (fun i => s (.inl i)) (fun i => s (.inr i)) (by
    have : Sum.elim (fun i => s (.inl i)) (fun i => s (.inr i)) = s := by funext x; rcases x with x | x <;> rfl
    rwa [this])
  rw [eval_discInv, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨i, τ, c, -, -, h3⟩ := (h1 p).mp hp
    exact ⟨i, Finset.mem_univ _, by_contra fun h => (h2 i).1 h ⟨τ, h3⟩⟩
  · rintro ⟨i, -, hi⟩
    obtain ⟨τ, h3, -⟩ := (h2 i).2 hi
    exact ⟨_, (h1 _).mpr ⟨i, τ, 1, one_ne_zero, rfl, h3⟩⟩

omit [CharZero k] [IsAlgClosed k] in
lemma singIdeal_isRadical (d : ℕ) (I : MvPolynomial Mon3 k) : (singIdeal d I).IsRadical :=
  Ideal.isRadical_iInf _ fun _ => Ideal.isRadical_iInf _ fun _ => Ideal.isRadical_iInf _ fun _ =>
    (RingHom.ker_isPrime _).isRadical

omit [CharZero k] [IsAlgClosed k] in
lemma mem_singIdeal {d : ℕ} {I : MvPolynomial Mon3 k} {x : chartRing d I} : x ∈ singIdeal d I ↔
    ∀ (f : CubicForm k) (h : evalAt I f ≠ 0), (∃ p, SingularAt f p) → chartEval d I f h x = 0 := by
  simp only [singIdeal, Ideal.mem_iInf, RingHom.mem_ker]

section
variable {D : ChartData k} (N : Nbhd D)
  (hN : ∀ s, eval s N.Θ.1 ≠ 0 → ((∃ p, SingularAt (sliceAt s) p) ↔ eval s (discInv k).1 = 0))
include hN

/-- Functions on the chart which vanish on singular surfaces vanish on `{Δ = 0}`. -/
lemma Nbhd.sing_le : (singIdeal D.d D.I).map N.ψ ≤
    (Ideal.span {algebraMap (invAlg k) (Localization.Away N.Θ) (discInv k)}).radical := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [mem_singIdeal] at hx
  obtain ⟨⟨R, ⟨_, n, rfl⟩⟩, hR⟩ := IsLocalization.surj (.powers N.Θ) (N.ψ x)
  replace hR : N.ψ x * algebraMap (invAlg k) _ (N.Θ ^ n) = algebraMap _ _ R := hR
  have h1 : R.1 * N.Θ.1 ∈ (Ideal.span {(discInv k).1}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro s hs
    have hs0 : eval s (discInv k).1 = 0 := by
      have := hs _ (Ideal.mem_span_singleton_self _)
      rwa [MvPolynomial.aeval_eq_eval] at this
    rw [MvPolynomial.aeval_eq_eval]
    change eval s (R.1 * N.Θ.1) = 0
    rw [map_mul]
    by_cases ht : eval s N.Θ.1 = 0
    · rw [ht, mul_zero]
    · have h2 := congrArg (invEval N.Θ s ht) hR
      have h3 : invEval N.Θ s ht (N.ψ x) = 0 :=
        (DFunLike.congr_fun (N.ψ_eval ht) x).trans (hx _ _ ((hN s ht).mpr hs0))
      rw [RingHom.map_mul, h3, zero_mul, invEval_algebraMap] at h2
      rw [← h2, zero_mul]
  obtain ⟨m, hm⟩ := h1
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.mp hm
  have hQi : HInvariant Q := inv_div ((R * N.Θ) ^ m).2 (discInv k).2 discInv_ne (hQ.symm.trans (mul_comm _ _))
  have h4 : (R * N.Θ) ^ m = ⟨Q, hQi⟩ * discInv k := Subtype.ext hQ.symm
  refine ⟨m, ?_⟩
  exact span_aux (R := invAlg k) (B := Localization.Away N.Θ) N.Θ R ⟨Q, hQi⟩ (discInv k) (N.ψ x) n m hR h4

/-- `Δ` vanishes where all functions which vanish on singular surfaces vanish. This uses that `ψ` is open. -/
lemma Nbhd.disc_mem : algebraMap (invAlg k) (Localization.Away N.Θ) (discInv k) ∈
    ((singIdeal D.d D.I).map N.ψ).radical := by
  haveI := loc_finiteType (k := k) N.Θ
  refine mem_radical_of_points (k := k) (B := Localization.Away N.Θ) _ _ fun w hw => ?_
  by_contra hδ
  obtain ⟨h, h1, h2⟩ := open_avoid (k := k) (A := chartRing D.d D.I) (B := Localization.Away N.Θ) N.ψ N.ψ_etale
    (algebraMap _ _ (discInv k)) w.toRingHom hδ
  have h3 : h ∉ singIdeal D.d D.I := fun h' => h1 (hw _ (Ideal.mem_map_of_mem _ h'))
  rw [mem_singIdeal] at h3
  push Not at h3
  obtain ⟨f, hf, hsing, h4⟩ := h3
  obtain ⟨w', h5, h6⟩ := h2 (RingHom.ker (chartEval D.d D.I f hf)) inferInstance h4
  obtain ⟨g, s, c, hg, hc, hs, hfc, hR⟩ := N.exists_of_point hf w' (N.point_over hf w' fun x hx => h6 x hx)
  exact h5 ((hR _).symm.trans ((hN s hs).mp (singular_of_glAct hg hc hfc hsing)))
end

/-- **Cor. `discriminant`, the preimage.** Near `0` the preimage of the locus of singular surfaces under
`ψ` is the hypersurface `Δ = 0`: on points, and as an equality of radicals. Moreover this locus is closed in a
neighbourhood `{h ≠ 0}` of `o`: a form there at which all functions of `singIdeal` vanish is singular.

The article claims that the locus is closed in all of `Mbar`; that is not proved here. -/
theorem thmC_disc_preimage (d : ℕ) (hd : 0 < d) (I : MvPolynomial Mon3 k) (hI : I.IsHomogeneous d)
    (hinv : IsInvariant I) (h₀ : evalAt I (f₀ : CubicForm k) ≠ 0) :
    ∃ θ : invAlg k, eval 0 θ.1 ≠ 0 ∧ ∃ hne : ∀ s, eval s θ.1 ≠ 0 → evalAt I (sliceAt s) ≠ 0,
      (∀ s, eval s θ.1 ≠ 0 → ((∃ p, SingularAt (sliceAt s) p) ↔ eval s (discInv k).1 = 0)) ∧
      (∃ ψ : chartRing d I →+* Localization.Away θ, IsEtaleHom (A := chartRing d I) (B := Localization.Away θ) ψ ∧
        (∀ s (hs : eval s θ.1 ≠ 0), (invEval θ s hs).comp ψ = chartEval d I (sliceAt s) (hne s hs)) ∧
        ((singIdeal d I).map ψ).radical =
          (Ideal.span {algebraMap (invAlg k) (Localization.Away θ) (discInv k)}).radical) ∧
      ∃ h : chartRing d I, chartEval d I f₀ h₀ h ≠ 0 ∧ ∀ (f : CubicForm k) (hf : evalAt I f ≠ 0),
        chartEval d I f hf h ≠ 0 → ((∀ x ∈ singIdeal d I, chartEval d I f hf x = 0) ↔ ∃ p, SingularAt f p) := by
  let D : ChartData k := ⟨d, hd, I, hI, hinv, h₀⟩
  obtain ⟨θ, hinv, h0, hθ⟩ := exists_sing (k := k)
  obtain ⟨N, hN₀⟩ := exists_nbhd D hinv h0
  have hN := fun s hs => hθ s (hN₀ s (N.ne₁ hs))
  haveI := loc_finiteType (k := k) N.Θ
  obtain ⟨h, h1, h3⟩ := open_avoid (k := k) (A := chartRing D.d D.I) (B := Localization.Away N.Θ) N.ψ N.ψ_etale
    1 (invEval N.Θ 0 N.Θ_zero) (by rw [map_one]; exact one_ne_zero)
  replace h1 : chartEval D.d D.I f₀ D.h₀ h ≠ 0 := fun e => h1 (by
    have : h ∈ RingHom.ker (chartEval D.d D.I f₀ D.h₀) := e
    rw [N.ker_zero] at this; exact this)
  refine ⟨N.Θ, N.Θ_zero, fun s hs => N.I_ne hs, hN, ⟨N.ψ, N.ψ_etale, fun s hs => N.ψ_eval hs, le_antisymm ?_ ?_⟩,
    h, h1, fun f hf hh => ⟨fun H => ?_, fun H x hx => mem_singIdeal.mp hx f hf H⟩⟩
  · exact Ideal.radical_le_radical_iff.mpr (N.sing_le hN)
  · exact Ideal.radical_le_radical_iff.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (N.disc_mem hN))
  · obtain ⟨w', -, h6⟩ := h3 (RingHom.ker (chartEval D.d D.I f hf)) inferInstance hh
    have h7 := N.point_over hf w' fun x hx => h6 x hx
    obtain ⟨g, s, c, hg, hc, hs, hfc, hR⟩ := N.exists_of_point hf w' h7
    have hle : ((singIdeal D.d D.I).map N.ψ).radical ≤ RingHom.ker w'.toRingHom := by
      rw [(RingHom.ker_isPrime w'.toRingHom).radical_le_iff, Ideal.map_le_iff_le_comap]
      exact fun x hx => (h7 x).trans (H x hx)
    have h8 : eval s (discInv k).1 = 0 := (hR _).trans (hle (N.disc_mem hN))
    refine singular_of_glAct (g := g⁻¹) (c := c⁻¹) ?_ (inv_ne_zero hc) ?_ ((hN s hs).mpr h8)
    · exact (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hg)).ne_zero
    · rw [hfc, glAct_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, ← glAct_mul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), glAct_one]

/-- **Theorem C, the locus of singular surfaces** (article Cor. `discriminant`): with its reduced structure it is
smooth of dimension 3 at `o`. -/
theorem thmC_disc_smooth (d : ℕ) (hd : 0 < d)
    (I : MvPolynomial Mon3 k) (hI : I.IsHomogeneous d) (hinv : IsInvariant I)
    (h : evalAt I (f₀ : CubicForm k) ≠ 0) :
    RegularQuotient (LocalRingAt d I f₀ h)
      ((singIdeal d I).map (algebraMap (chartRing d I) (LocalRingAt d I f₀ h))) 3 := by
  let D : ChartData k := ⟨d, hd, I, hI, hinv, h⟩
  obtain ⟨θ, hinv, h0, hθ⟩ := exists_sing (k := k)
  obtain ⟨N, hN⟩ := exists_nbhd D hinv h0
  have hN' := fun s hs => hθ s (hN s (N.ne₁ hs))
  have hne : N.Θ ≠ 0 := fun e => N.Θ_zero (by rw [e]; exact map_zero _)
  exact etale_disc (k := k) (A := chartRing D.d D.I) (R := invAlg k) N.Θ hne N.ψ N.ψ_etale
    (invEval N.Θ 0 N.Θ_zero) (invEval_surjective N.Θ 0 N.Θ_zero) (RingHom.ker (chartEval D.d D.I f₀ D.h₀)) N.ker_zero
    (singIdeal D.d D.I) (singIdeal_isRadical _ _) (discInv k) (N.sing_le hN') (N.disc_mem hN')
    (tauE k) (fun R => (tauE_fst R).trans (invEval_algebraMap N.Θ 0 N.Θ_zero R).symm)
    (by rw [tauE_fst, eval_discInv]; simp) tauE_disc_ne 3 (invAlg_dim.trans (by norm_num))

end CubicGIT
