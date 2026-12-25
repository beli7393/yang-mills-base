# Uniform-bound review: OneCubeEstimate (D)

Source: hexagon:2610.00341v3 §X, Definition 42, Theorems 43 and 45, and §X.G item (D), pp. 21–22, 34–41. Status: devil's-advocate review, 2026-12-25.

## What the uniform constant depends on
- Definition 42 (p. 21) defines D(n,α) from C_{V,j} (a supremum over boundary link changes at coupling β) and K_c. The constant is α; N_n=(n/2)^4 depends only on n.
- Theorem 43 (p. 21) uses Lemma 81 with θ=αe^{λρ_n}, ρ_n=2n, λ<log(1/α)/(2n); it gives transfer-matrix gap ≥ log(1/α)/(2n). No β-dependent constant is hidden in this implication.
- Theorem 45 (pp. 21–22) uses the same α at every scale and n_k a_k≤ℓ. The physical gap is m*=log(1/α)/(2ℓ). It depends only on (α,ℓ), not on k or β.
- Therefore the uniform step is exactly hypothesis (D) on p. 34: one α<1 and one ℓ>0, with D(n_k,α) and n_k a_k≤ℓ for every k along β=β(a)→∞.

## Does the paper close it?
- No. §X.G p. 34 states (D) and says it is not proved here or known elsewhere. Theorems 43 and 45 are conditional on (D).
- Proposition 68 p. 36 gives an explicit strong-coupling constant α̂_n=c0/(1−12c0)(20/n−8/n²), SU(2): β_W/(1−3β_W)(5/n−2/n²), valid with 12c0<1 (|β_W|<1/3). p. 37 says it does not extend the range because 12c0<1 is the single-link condition itself; along β→∞ c0 grows, so this formula cannot supply fixed α<1 for all k.
- p. 36 says none of the four facts in §X.H decides (D) along the tuning, where n and β both grow.
- Thus the paper does not hide the constant: the missing uniform estimate is an explicit open hypothesis, and its conditional theorems are honest.

## Where a uniform bound could fail
- Gauge choice: Remark 63 p. 34 says D can fail in the forest/axial gauge if gauge-fixed links fluctuate on all scales; it may need block-averaged variables and becomes part of the RG problem. In the Gaussian model, Prop. 64 pp. 34–35 gives α_n=1 (D fails for every α<1) when the mass term t=0; the uniform bound works only for t>0 (p. 35). 4D Yang–Mills has no such mass term.
- Necessary disorder: Theorem 69 p. 37 and Prop. 76 p. 40 show D forces forest-gauge variables in a cube with trivial exterior to stay away from the identity. Along the tuning this is not a contradiction (n~1/a, β~log(1/a)), but disorder of gauge-fixed variables at a fixed physical scale is not proved (p. 40).
- Proof route: Prop. 77 and p. 41 show that bounds on a single-line conditional law, uniform in the exterior, are no better than e^{−b/1280} and cannot give (D) along the tuning. A proof must keep joint resampling of transverse links or small probability of exteriors (p. 41).
- Scale control: Prop. 74 p. 40 gives the necessary size n⁴ ≥ 2(1−α)b/(5L_N(b)) (at least order (b/log b)^{1/4}); this is compatible with tuning but grows with b and blows up as α↑1. Also TuningFamily in Lean does not assume n_k a_k is bounded; if n_k a_k→∞, the physical gap m*=log(1/α)/(2ℓ) goes to 0. The paper's (D) assumes n_k a_k≤ℓ.

## Verdict
The paper is incomplete but honest: it proves D(n,α)⟹gap, states (D) as open, and lists serious obstructions. It does not close the uniform constant. Next test: prove a uniform average of C_{V,j} with joint transverse-link resampling, or prove failure in the forest gauge and move to block-averaged variables.
