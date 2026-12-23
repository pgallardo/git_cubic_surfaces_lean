import GITCubicSurfaces.Luna.PointsB

/-!
# `Y` is homogeneous, hence smooth, and tangent vectors lift to `GL₄ × W`

Blueprint M8.3, continued. `GL₄` acts from the left, and an equivariant map `GL₄ → W` gives a
translation. Together they act transitively on the points.
-/

set_option linter.style.haveILetI false

open MvPolynomial Matrix Algebra

namespace CubicGIT

universe u
variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- `ringB 1`. -/
noncomputable abbrev B1 : Subalgebra k (Y1 k → k) := ringB 1

variable (k) in
/-- An automorphism of `Y1` compatible with the relation. -/
structure Auto where
  f : Y1 k → Y1 k
  g : Y1 k → Y1 k
  fg : ∀ p, f (g p) = p
  gf : ∀ p, g (f p) = p
  hf : ∀ F ∈ C1 k, (fun p => F (f p)) ∈ C1 k
  hg : ∀ F ∈ C1 k, (fun p => F (g p)) ∈ C1 k
  rf : ∀ p p', Rel p.1 p'.1 → Rel (f p).1 (f p').1
  rg : ∀ p p', Rel p.1 p'.1 → Rel (g p).1 (g p').1

namespace Auto

def symm (a : Auto k) : Auto k := ⟨a.g, a.f, a.gf, a.fg, a.hg, a.hf, a.rg, a.rf⟩

def trans (a b : Auto k) : Auto k where
  f := fun p => a.f (b.f p)
  g := fun p => b.g (a.g p)
  fg p := by rw [b.fg, a.fg]
  gf p := by rw [a.gf, b.gf]
  hf F hF := b.hf _ (a.hf F hF)
  hg F hF := a.hg _ (b.hg F hF)
  rf p p' h := a.rf _ _ (b.rf _ _ h)
  rg p p' h := b.rg _ _ (a.rg _ _ h)

/-- The automorphism of `C1`. -/
noncomputable def eC (a : Auto k) : C1 k ≃ₐ[k] C1 k :=
  AlgEquiv.ofAlgHom
    (AlgHom.mk' ⟨⟨⟨fun F => ⟨fun p => F.1 (a.f p), a.hf _ F.2⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
      fun _ _ => rfl)
    (AlgHom.mk' ⟨⟨⟨fun F => ⟨fun p => F.1 (a.g p), a.hg _ F.2⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
      fun _ _ => rfl)
    (AlgHom.ext fun F => Subtype.ext (funext fun p => congrArg F.1 (a.gf p)))
    (AlgHom.ext fun F => Subtype.ext (funext fun p => congrArg F.1 (a.fg p)))

/-- The automorphism of `B1`. -/
noncomputable def eB (a : Auto k) : B1 k ≃ₐ[k] B1 k :=
  AlgEquiv.ofAlgHom
    (AlgHom.mk' ⟨⟨⟨fun F => ⟨fun p => F.1 (a.f p), a.hf _ F.2.1, fun _ _ h => F.2.2 _ _ (a.rf _ _ h)⟩,
      rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ fun _ _ => rfl)
    (AlgHom.mk' ⟨⟨⟨fun F => ⟨fun p => F.1 (a.g p), a.hg _ F.2.1, fun _ _ h => F.2.2 _ _ (a.rg _ _ h)⟩,
      rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ fun _ _ => rfl)
    (AlgHom.ext fun F => Subtype.ext (funext fun p => congrArg F.1 (a.gf p)))
    (AlgHom.ext fun F => Subtype.ext (funext fun p => congrArg F.1 (a.fg p)))

end Auto

/-- Left multiplication. -/
noncomputable def leftMul (g₀ : Matrix (Fin 4) (Fin 4) k) (h : g₀.det ≠ 0) (p : Y1 k) : Y1 k :=
  ⟨(g₀ * p.1.1, p.1.2), by rw [Matrix.det_mul]; exact mul_ne_zero h p.2.1, p.2.2⟩

lemma leftMul_mem (g₀ : Matrix (Fin 4) (Fin 4) k) (h : g₀.det ≠ 0) {F : Y1 k → k} (hF : F ∈ C1 k) :
    (fun p => F (leftMul g₀ h p)) ∈ C1 k := by
  refine ringC_comp (C1 k) (leftMul g₀ h) (fun i j => ?_) (fun i => coord_mem i) ?_ ?_ hF
  · have : (fun x : Y1 k => (leftMul g₀ h x).1.1 i j) = ∑ l, (fun x : Y1 k => g₀ i l * x.1.1 l j) := by
      funext x
      change (g₀ * x.1.1) i j = _
      rw [Matrix.mul_apply, Finset.sum_apply]
    rw [this]
    exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (entry_mem l j)
  · have : (fun x : Y1 k => ((leftMul g₀ h x).1.1.det)⁻¹) = fun x : Y1 k => (g₀.det)⁻¹ * (x.1.1.det)⁻¹ := by
      funext x
      change ((g₀ * x.1.1).det)⁻¹ = _
      rw [Matrix.det_mul, mul_inv]
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) detInv_mem
  · simp only [map_one, inv_one]; exact Subalgebra.one_mem _

lemma leftMul_rel (g₀ : Matrix (Fin 4) (Fin 4) k) (h : g₀.det ≠ 0) (p p' : Y1 k) (hr : Rel p.1 p'.1) :
    Rel (leftMul g₀ h p).1 (leftMul g₀ h p').1 := by
  obtain ⟨d, σ, a, hd, ha, h1, h2⟩ := hr
  refine ⟨d, σ, a, hd, ha, ?_, h2⟩
  change g₀ * p.1.1 = g₀ * p'.1.1 * _
  rw [h1, Matrix.mul_assoc]

noncomputable def autoL (g₀ : Matrix (Fin 4) (Fin 4) k) (h : g₀.det ≠ 0) : Auto k :=
  have hu : IsUnit g₀.det := isUnit_iff_ne_zero.mpr h
  have h' : (g₀⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ hu).ne_zero
  { f := leftMul g₀ h
    g := leftMul g₀⁻¹ h'
    fg := fun p => Subtype.ext (Prod.ext (by
      change g₀ * (g₀⁻¹ * p.1.1) = _
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]) rfl)
    gf := fun p => Subtype.ext (Prod.ext (by
      change g₀⁻¹ * (g₀ * p.1.1) = _
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]) rfl)
    hf := fun _ hF => leftMul_mem _ _ hF
    hg := fun _ hF => leftMul_mem _ _ hF
    rf := leftMul_rel _ _
    rg := leftMul_rel _ _ }

/-! ### Equivariant maps to `W` -/

/-- `g_{p,j} g_{q,j'} + g_{q,j} g_{p,j'}` for `{i, j, j'} = {0, 1, 2}`. -/
def Ei (p q : Fin 4) (i : Fin 3) (g : Matrix (Fin 4) (Fin 4) k) : k :=
  g p (i + 1).castSucc * g q (i + 2).castSucc + g q (i + 1).castSucc * g p (i + 2).castSucc

/-- The equivariant map, on coordinates. -/
noncomputable def sg (p q : Fin 4) (e : ℕ) (i : Fin 3) (g : Matrix (Fin 4) (Fin 4) k) : k :=
  Ei p q i g ^ e * g 3 3 ^ (8 - 2 * e) * (g.det)⁻¹ ^ 2

lemma mul_hMat_cast (g : Matrix (Fin 4) (Fin 4) k) (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k)
    (i : Fin 4) (j : Fin 3) :
    (g * (d • hMat σ a)) i j.castSucc = d * a j * g i (σ j).castSucc := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j).castSucc]
  · rw [Matrix.smul_apply, hMat_cast, ite_eq_left rfl, smul_eq_mul]; ring
  · intro l _ hl
    rw [Matrix.smul_apply, hMat_cast, ite_eq_right hl, smul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_hMat_last (g : Matrix (Fin 4) (Fin 4) k) (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k)
    (i : Fin 4) : (g * (d • hMat σ a)) i 3 = d * g i 3 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 3]
  · rw [Matrix.smul_apply, hMat_last, ite_eq_left rfl, smul_eq_mul]; ring
  · intro l _ hl
    rw [Matrix.smul_apply, hMat_last, ite_eq_right hl, smul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma hMat_transpose (σ : Equiv.Perm (Fin 3)) : (hMat σ (1 : Fin 3 → k))ᵀ = hMat σ⁻¹ 1 := by
  ext i j
  rw [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · rfl
  · rw [hMat_cast]
    change hMat σ 1 j.castSucc 3 = _
    rw [hMat_last]
    exact (ite_eq_right (Fin.castSucc_lt_last j).ne).trans (ite_eq_right (Fin.castSucc_lt_last _).ne').symm
  · rw [hMat_cast]
    change _ = hMat σ⁻¹ 1 i.castSucc 3
    rw [hMat_last]
    exact (ite_eq_right (Fin.castSucc_lt_last _).ne').trans (ite_eq_right (Fin.castSucc_lt_last i).ne).symm
  · rw [hMat_cast, hMat_cast]
    simp only [Fin.castSucc_inj, Equiv.Perm.eq_inv_iff_eq, Pi.one_apply, eq_comm]

lemma det_perm_sq (σ : Equiv.Perm (Fin 3)) : (hMat σ (1 : Fin 3 → k)).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (hMat_mul σ⁻¹ σ (1 : Fin 3 → k))
  rwa [inv_mul_cancel, hMat_one, Matrix.det_one, Matrix.det_mul, ← hMat_transpose, Matrix.det_transpose,
    ← pow_two] at h

lemma det_dhMat_sq (d : k) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1) :
    (d • hMat σ a).det ^ 2 = d ^ 8 := by
  rw [smul_hMat, Matrix.det_mul, mul_pow, det_perm_sq, det_hMat_one _ _ ha]; ring

lemma perm_idx : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3),
    (σ (i + 1) = σ i + 1 ∧ σ (i + 2) = σ i + 2) ∨ (σ (i + 1) = σ i + 2 ∧ σ (i + 2) = σ i + 1) := by
  decide

lemma prod_other (a : Fin 3 → k) (ha : ∏ i, a i = 1) (i : Fin 3) : a i * (a (i + 1) * a (i + 2)) = 1 := by
  rw [Fin.prod_univ_three] at ha
  fin_cases i
  · change a 0 * (a 1 * a 2) = 1; rw [← ha]; ring
  · change a 1 * (a 2 * a 0) = 1; rw [← ha]; ring
  · change a 2 * (a 0 * a 1) = 1; rw [← ha]; ring

lemma Ei_mul (p q : Fin 4) (i : Fin 3) (g : Matrix (Fin 4) (Fin 4) k) (d : k) (σ : Equiv.Perm (Fin 3))
    (a : Fin 3 → k) :
    Ei p q i (g * (d • hMat σ a)) = d ^ 2 * (a (i + 1) * a (i + 2)) * Ei p q (σ i) g := by
  simp only [Ei, mul_hMat_cast]
  rcases perm_idx σ i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring

lemma sg_mul (p q : Fin 4) (e : ℕ) (he : e ≤ 4) (i : Fin 3) (g : Matrix (Fin 4) (Fin 4) k) (d : k)
    (hd : d ≠ 0) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1) :
    a i ^ e * sg p q e i (g * (d • hMat σ a)) = sg p q e (σ i) g := by
  have h1 : ((g * (d • hMat σ a)).det)⁻¹ ^ 2 = (d ^ 8)⁻¹ * (g.det)⁻¹ ^ 2 := by
    rw [Matrix.det_mul, inv_pow, mul_pow, det_dhMat_sq d σ a ha, mul_inv, inv_pow, mul_comm]
  have h2 : a i ^ e * (a (i + 1) * a (i + 2)) ^ e = 1 := by rw [← mul_pow, prod_other a ha, one_pow]
  have h3 : (d ^ 2) ^ e * d ^ (8 - 2 * e) = d ^ 8 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [sg, sg, h1, Ei_mul, mul_hMat_last, mul_pow, mul_pow, mul_pow]
  calc _ = (a i ^ e * (a (i + 1) * a (i + 2)) ^ e) * ((d ^ 2) ^ e * d ^ (8 - 2 * e)) * (d ^ 8)⁻¹ *
        (Ei p q (σ i) g ^ e * g 3 3 ^ (8 - 2 * e) * (g.det)⁻¹ ^ 2) := by ring
    _ = _ := by rw [h2, h3, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hd), one_mul]

lemma sg_one (i₀ i : Fin 3) (e : ℕ) (he : e ≠ 0) :
    sg (i₀ + 1).castSucc (i₀ + 2).castSucc e i (1 : Matrix (Fin 4) (Fin 4) k) = if i = i₀ then 1 else 0 := by
  have : Ei (i₀ + 1).castSucc (i₀ + 2).castSucc i (1 : Matrix (Fin 4) (Fin 4) k) = if i = i₀ then 1 else 0 := by
    simp only [Ei, Matrix.one_apply, Fin.castSucc_inj]
    fin_cases i₀ <;> fin_cases i <;> simp
  rw [sg, this, Matrix.det_one, Matrix.one_apply_eq]
  split_ifs <;> simp [he]

/-- The equivariant map `GL₄ → W` with value `s₀` at `1`. -/
noncomputable def sig (s₀ : Fin 3 ⊕ Fin 3 → k) (g : Matrix (Fin 4) (Fin 4) k) : Fin 3 ⊕ Fin 3 → k :=
  Sum.elim (fun i => ∑ i₀ : Fin 3, s₀ (.inl i₀) * sg (i₀ + 1).castSucc (i₀ + 2).castSucc 3 i g)
    (fun i => ∑ i₀ : Fin 3, s₀ (.inr i₀) * sg (i₀ + 1).castSucc (i₀ + 2).castSucc 2 i g)

lemma sig_one (s₀ : Fin 3 ⊕ Fin 3 → k) : sig s₀ 1 = s₀ := by
  funext x
  rcases x with i | i <;> simp [sig, sg_one]

lemma sig_mul (s₀ : Fin 3 ⊕ Fin 3 → k) (g : Matrix (Fin 4) (Fin 4) k) (d : k) (hd : d ≠ 0)
    (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1) :
    sig s₀ g = sliceAct σ a (sig s₀ (g * (d • hMat σ a))) := by
  funext x
  rcases x with i | i
  · simp only [sig, sliceAct, Sum.elim_inl]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [mul_left_comm, sg_mul _ _ 3 (by norm_num) _ g d hd σ a ha, Equiv.apply_symm_apply]
  · simp only [sig, sliceAct, Sum.elim_inr]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [mul_left_comm, sg_mul _ _ 2 (by norm_num) _ g d hd σ a ha, Equiv.apply_symm_apply]

lemma sg_mem (p q : Fin 4) (e : ℕ) (i : Fin 3) : (fun x : Y1 k => sg p q e i x.1.1) ∈ C1 k := by
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ e)
    (Subalgebra.pow_mem _ (entry_mem 3 3) _)) (Subalgebra.pow_mem _ detInv_mem 2)
  exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (entry_mem _ _) (entry_mem _ _))
    (Subalgebra.mul_mem _ (entry_mem _ _) (entry_mem _ _))

lemma sig_mem (s₀ : Fin 3 ⊕ Fin 3 → k) (x : Fin 3 ⊕ Fin 3) :
    (fun p : Y1 k => sig s₀ p.1.1 x) ∈ C1 k := by
  rcases x with i | i
  · have : (fun p : Y1 k => sig s₀ p.1.1 (.inl i)) = ∑ i₀ : Fin 3, fun p : Y1 k =>
        s₀ (.inl i₀) * sg (i₀ + 1).castSucc (i₀ + 2).castSucc 3 i p.1.1 := by
      funext p; rw [Finset.sum_apply]; rfl
    rw [this]
    exact Subalgebra.sum_mem _ fun i₀ _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (sg_mem ..)
  · have : (fun p : Y1 k => sig s₀ p.1.1 (.inr i)) = ∑ i₀ : Fin 3, fun p : Y1 k =>
        s₀ (.inr i₀) * sg (i₀ + 1).castSucc (i₀ + 2).castSucc 2 i p.1.1 := by
      funext p; rw [Finset.sum_apply]; rfl
    rw [this]
    exact Subalgebra.sum_mem _ fun i₀ _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (sg_mem ..)

/-- Translation by `sig s₀`. -/
noncomputable def trl (s₀ : Fin 3 ⊕ Fin 3 → k) (p : Y1 k) : Y1 k :=
  ⟨(p.1.1, p.1.2 + sig s₀ p.1.1), p.2.1, by simp⟩

lemma trl_mem (s₀ : Fin 3 ⊕ Fin 3 → k) {F : Y1 k → k} (hF : F ∈ C1 k) :
    (fun p => F (trl s₀ p)) ∈ C1 k := by
  refine ringC_comp (C1 k) (trl s₀) (fun i j => entry_mem i j) (fun i => ?_) detInv_mem ?_ hF
  · exact Subalgebra.add_mem _ (coord_mem i) (sig_mem s₀ i)
  · simp only [map_one, inv_one]; exact Subalgebra.one_mem _

lemma sliceAct_add (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (s t : Fin 3 ⊕ Fin 3 → k) :
    sliceAct σ a (s + t) = sliceAct σ a s + sliceAct σ a t := by
  funext x; rcases x with i | i <;> simp [sliceAct, mul_add]

lemma trl_rel (s₀ : Fin 3 ⊕ Fin 3 → k) (p p' : Y1 k) (h : Rel p.1 p'.1) :
    Rel (trl s₀ p).1 (trl s₀ p').1 := by
  obtain ⟨d, σ, a, hd, ha, h1, h2⟩ := h
  refine ⟨d, σ, a, hd, ha, h1, ?_⟩
  change p'.1.2 + sig s₀ p'.1.1 = sliceAct σ a (p.1.2 + sig s₀ p.1.1)
  rw [sliceAct_add, h1, ← sig_mul s₀ p'.1.1 d hd σ a ha, h2]

lemma sig_neg (s₀ : Fin 3 ⊕ Fin 3 → k) (g : Matrix (Fin 4) (Fin 4) k) : sig (-s₀) g = - sig s₀ g := by
  funext x; rcases x with i | i <;> simp [sig]

noncomputable def autoT (s₀ : Fin 3 ⊕ Fin 3 → k) : Auto k where
  f := trl s₀
  g := trl (-s₀)
  fg p := Subtype.ext (Prod.ext rfl (by
    change p.1.2 + sig (-s₀) p.1.1 + sig s₀ p.1.1 = _; rw [sig_neg]; abel))
  gf p := Subtype.ext (Prod.ext rfl (by
    change p.1.2 + sig s₀ p.1.1 + sig (-s₀) p.1.1 = _; rw [sig_neg]; abel))
  hf _ hF := trl_mem _ hF
  hg _ hF := trl_mem _ hF
  rf := trl_rel _
  rg := trl_rel _

variable (k) in
/-- The base point `(1, 0)`. -/
def pt₁ : Y1 k := ⟨(1, 0), by simp, by simp⟩

lemma exists_auto (p : Y1 k) : ∃ a : Auto k, a.f (pt₁ k) = p := by
  refine ⟨(autoL p.1.1 p.2.1).trans (autoT p.1.2), Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact Matrix.mul_one _
  · change (0 : Fin 3 ⊕ Fin 3 → k) + sig p.1.2 1 = _
    rw [sig_one, zero_add]

lemma exists_auto' (p p' : Y1 k) : ∃ a : Auto k, a.f p = p' := by
  obtain ⟨a, ha⟩ := exists_auto p
  obtain ⟨b, hb⟩ := exists_auto p'
  refine ⟨b.trans a.symm, ?_⟩
  change b.f (a.g p) = p'
  rw [← ha, a.gf, hb]

instance C1_isDomain : IsDomain (C1 k) := by
  refine fnAway_isDomain (fun h => ?_) qY_ne qY_surj
  have := qY_ne (pt₁ k)
  rw [h, map_zero] at this; exact this rfl

/-- The inclusion. -/
noncomputable def iBC : B1 k →ₐ[k] C1 k := Subalgebra.inclusion ringB_le

lemma iBC_inj : Function.Injective (iBC (k := k)) := Subalgebra.inclusion_injective _

instance B1_isDomain : IsDomain (B1 k) := iBC_inj.isDomain iBC.toRingHom

variable [IsAlgClosed k]

lemma ne_zero_pt {R : Subalgebra k (Y1 k → k)} {f : R} (hf : f ≠ 0) : ∃ p, f.1 p ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (Subtype.ext (funext h))

instance B1_smooth : Algebra.Smooth k (B1 k) := by
  obtain ⟨f, hf, hsm⟩ := exists_smooth_locus (k := k) (S := B1 k)
  obtain ⟨p, hp⟩ := ne_zero_pt hf
  refine smooth_of_points fun x => ?_
  obtain ⟨q, rfl⟩ := B1_exists_pt x
  obtain ⟨a, ha⟩ := exists_auto' q p
  refine isSmoothAt_of_algEquiv a.eB _ ?_
  have : (evPt (B1 k) q).comp a.eB.toAlgHom = evPt (B1 k) p := by
    rw [← ha]; rfl
  rw [this]
  exact hsm _ hp

/-- Tangent vectors of `Y` lift to `GL₄ × W`. -/
lemma exists_lift (q : Y1 k) (δ : B1 k →ₗ[k] k) (hδ : IsPtDer (evPt (B1 k) q) δ) :
    ∃ D : C1 k →ₗ[k] k, IsPtDer (evPt (C1 k) q) D ∧ ∀ b, D (iBC b) = δ b := by
  haveI : Algebra.FiniteType k (C1 k) := fnAway_finiteType qY_ne qY_surj
  obtain ⟨f, hf, hl⟩ := exists_lift_locus (k := k) iBC iBC_inj
  obtain ⟨p, hp⟩ := ne_zero_pt hf
  obtain ⟨a, ha⟩ := exists_auto' p q
  -- transport by `a`: functions at `q` are pulled back to functions at `p`
  obtain ⟨D, hD, hDδ⟩ := hl (evPt (C1 k) p) hp (δ ∘ₗ a.symm.eB.toLinearMap) (by
    intro b c
    change δ (a.symm.eB (b * c)) = _
    rw [map_mul, hδ]
    have h1 : ∀ b : B1 k, evPt (B1 k) q (a.symm.eB b) = b.1 p := fun b => by
      change b.1 (a.g q) = _; rw [← ha, a.gf]
    rw [h1, h1]; rfl)
  refine ⟨D ∘ₗ a.eC.toLinearMap, ?_, fun b => ?_⟩
  · intro b c
    change D (a.eC (b * c)) = _
    rw [map_mul, hD]
    have h1 : ∀ b : C1 k, evPt (C1 k) p (a.eC b) = b.1 q := fun b => by
      change b.1 (a.f p) = _; rw [ha]
    rw [h1, h1]; rfl
  · have : a.eC (iBC b) = iBC (a.eB b) := rfl
    change D (a.eC (iBC b)) = _
    rw [this, hDδ]
    change δ (a.symm.eB (a.eB b)) = _
    congr 1
    exact Subtype.ext (funext fun x => congrArg b.1 (a.fg x))

end CubicGIT
