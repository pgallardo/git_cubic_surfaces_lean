# Design for M8 (the part of Theorem C that uses Luna's lemma)

Written before the Lean work, 2026-12-21. It replaces the outline of M8.2 to M8.10 in `blueprint.md` where the two differ.

## Models

Rings are algebras of functions on explicit sets of points. Then group actions are precomposition, and equivariance is immediate.

- **X.** Fix an invariant I, homogeneous of degree d > 0, with I(f₀) ≠ 0. X = {f : I(f) ≠ 0}. A = functions P/Iⁿ on X with P homogeneous of degree nd. So Spec A = D₊(I) in ℙ(V), and A^{SL₄} is `chartRing d I`.
- **Y.** Use GL₄ in place of SL₄, and the full stabilizer 𝐇 = {c · hMat σ a} of [f₀] in GL₄. Then GL₄ ×^𝐇 W = SL₄ ×^H̃ W, and the ring upstairs is C = k[g_ij, u, v][1/det], a localization of a polynomial ring. B = C^𝐇, and B_θ on θ(s) ≠ 0, for θ an H-invariant multiple of s ↦ I(F_s).
- **φ** : A → B_θ, (φF)(g, s) = F(g · F_s).

## Smoothness and étaleness without quotient theory

1. A is smooth: on the chart x_m ≠ 0 it is a retract of k[V][1/(I x_m)] (x_j ↦ x_j/x_m).
2. B is finitely generated: weight-zero monomials (Gordan's lemma), then invariants of the finite group S₃ (Noether).
3. Every maximal ideal of B is a point (g, s). This uses averaging over a finite subgroup μ_N³ ⋊ S₃ in place of a Reynolds operator.
4. GL₄ and the translations (g, s) ↦ (g, s + σ(g)), for 𝐇-equivariant σ : GL₄ → W, act on Y and act transitively on its points. B is a domain, so it is smooth at the generic point, hence at some point, hence everywhere.
5. In the same way every point derivation of B lifts to C.
6. φ is étale at y₀ = (1, 0): by 5 the tangent map is M₄ ⊕ W → V/kf₀, (M, s) ↦ M·f₀ + h(s). Its kernel is Lie 𝐇 (Lemma `normal`), which acts by zero on B.

## After Luna's lemma

- Points of B_θ are pairs (point of X, point of W/​/H) with the same image, which gives the stabilizer statement in (c). The statement on closed orbits follows from M7.
- Smoothness of the quotient at o: a flat local map to a regular local ring descends regularity (Tau Ceti).
- Discriminant: étale over reduced is reduced (Tau Ceti), and étale maps are open. This avoids finite generation of A^{SL₄}, which the blueprint asked for.
