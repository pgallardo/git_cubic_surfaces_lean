import Slice
open MvPolynomial Matrix
namespace CubicGIT
universe u
variable {k : Type u} [Field k]
lemma hMat_cast (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (i : Fin 4) (j : Fin 3) :
    hMat σ a i (Fin.castSucc j) = if i = (σ j).castSucc then a j else 0 := by
  unfold hMat; rw [Matrix.of_apply]; exact Fin.lastCases_castSucc ..
lemma hMat_last (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (i : Fin 4) :
    hMat σ a i 3 = if i = 3 then 1 else 0 := by
  unfold hMat; rw [Matrix.of_apply]; exact Fin.lastCases_last ..
lemma subst_hMat_cast (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (j : Fin 3) :
    subst (hMat σ a) (X (Fin.castSucc j)) = C (a j) * X (σ j).castSucc := by
  rw [subst_X]
  simp only [hMat_cast, apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
lemma subst_hMat_last (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) :
    subst (hMat σ a) (X 3) = X 3 := by
  rw [subst_X]
  simp only [hMat_last, apply_ite C, map_zero, map_one, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
lemma subst_C (g : Matrix (Fin 4) (Fin 4) k) (c : k) : subst g (C c) = C c := by
  simp [subst]
lemma ringId {R : Type*} [CommRing R] (a u v x w : R) :
    u * (a * x) ^ 3 + v * ((a * x) ^ 2 * w) = a ^ 3 * u * x ^ 3 + a ^ 2 * v * (x ^ 2 * w) := by ring
set_option maxHeartbeats 2000000 in
lemma aux (φ : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k) (σ : Equiv.Perm (Fin 3))
    (a u v : Fin 3 → k) (ha : ∏ i, a i = 1)
    (h3 : φ (X 3) = X 3) (hj : ∀ j : Fin 3, φ (X (Fin.castSucc j)) = C (a j) * X (σ j).castSucc) :
    φ (∏ j : Fin 3, X (Fin.castSucc j) + X 3 ^ 3 +
        ∑ i : Fin 3, (C (u i) * X (Fin.castSucc i) ^ 3 + C (v i) * (X (Fin.castSucc i) ^ 2 * X 3))) =
      ∏ j : Fin 3, X (Fin.castSucc j) + X 3 ^ 3 +
        ∑ i : Fin 3, (C (a (σ.symm i) ^ 3 * u (σ.symm i)) * X (Fin.castSucc i) ^ 3 +
          C (a (σ.symm i) ^ 2 * v (σ.symm i)) * (X (Fin.castSucc i) ^ 2 * X 3)) := by
  have hC : ∀ c : k, φ (C c) = C c := fun c => φ.commutes c
  have hp : ∏ j : Fin 3, (C (a j) * X (σ j).castSucc : MvPolynomial (Fin 4) k) =
      ∏ j : Fin 3, X (Fin.castSucc j) := by
    rw [Finset.prod_mul_distrib, ← map_prod, ha, map_one, one_mul]
    exact Equiv.prod_comp σ (fun i => (X (Fin.castSucc i) : MvPolynomial (Fin 4) k))
  have hs := Equiv.sum_comp σ (fun i => (C (a (σ.symm i) ^ 3 * u (σ.symm i)) * X (Fin.castSucc i) ^ 3 +
          C (a (σ.symm i) ^ 2 * v (σ.symm i)) * (X (Fin.castSucc i) ^ 2 * X 3) : MvPolynomial (Fin 4) k))
  rw [← hs]
  simp only [map_add, map_mul, map_pow, map_prod, map_sum, h3, hj, hC, hp, Equiv.symm_apply_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  exact ringId _ _ _ _ _

set_option maxHeartbeats 400000 in
theorem slice_equivariant' (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → k) (ha : ∏ i, a i = 1)
    (s : Fin 3 ⊕ Fin 3 → k) :
    subst (hMat σ a) (sliceForm (fun i => s (.inl i)) (fun i => s (.inr i))).1 =
      (sliceForm (fun i => sliceAct σ a s (.inl i)) (fun i => sliceAct σ a s (.inr i))).1 := by
  have e3 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) k) = ∏ j : Fin 3, X (Fin.castSucc j) := by
    rw [Fin.prod_univ_three, show Fin.castSucc (0 : Fin 3) = 0 from rfl,
      show Fin.castSucc (1 : Fin 3) = 1 from rfl, show Fin.castSucc (2 : Fin 3) = 2 from rfl]
  have h1 := subst_hMat_last σ a
  have h2 := subst_hMat_cast σ a
  generalize subst (hMat σ a) = φ at h1 h2 ⊢
  have := aux φ σ a (fun i => s (.inl i)) (fun i => s (.inr i)) ha h1 h2
  rw [← e3] at this
  exact this
end CubicGIT
#print axioms CubicGIT.slice_equivariant'
