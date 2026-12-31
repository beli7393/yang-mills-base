# Honest reassessment of T5 (cube comparison)

Date: 2026-12-31. Status: **not proved; no new sub-lemma added**. This note
states T5 with its constants, tries to prove it from the work already in the
project, marks the first failing step, names the extra lemma T5 needs, checks
the named literature, and gives a verdict.

## 1. T5 exactly, with constants

T5 is the cube-comparison step in
[uniform-average-step.md](uniform-average-step.md) §3.2:

> **T5.** Bound the cube influence `C_{V,j}` by a sum or average of one-link
> coefficients `ε_{e,j}(b) ≤ tanh(12 b)` over the links `e ∈ V` affected by
> the boundary link `j`.

The constants it must deliver to step **S4** of
[pressure-bound.md](pressure-bound.md) are the following. For every scale
`k` of a continuum tuning:

- lattice spacing `a_k > 0`, `a_k → 0`;
- coupling `β_W,k ≥ 0`, `β_W,k → ∞` (Hexagon `β_k = β_W,k / 4 → ∞`);
- even cube side `n_k ≥ 2` with one fixed `ℓ > 0` and `n_k a_k ≤ ℓ`;
- cube `V_k` of side `n_k`, outside links `j ∈ A \ V_k`, and the 64 residue
  classes `c ∈ Fin 64` modulo `2ℤ^4`;
- nonnegative weights `B_{k,j}` with
  `C_{V_k,j} ≤ B_{k,j}` for all `j ∈ A \ V_k`, and
  `∑_{j∈c\V_k} B_{k,j} ≤ α N_{n_k}` with `N_n = (n/2)^4`;
- **one fixed `α ∈ (0, 1)` and one fixed `ℓ > 0`**, independent of `a_k`,
  `β_W,k`, `n_k`, and `k`.

The influence is measured in total variation:
`TV(μ, ν) = sup_{|f|≤1} |∫ f d(μ - ν)| = (1/2) ∫ |dμ/dν - 1| dν`, and
`C_{V,j} = sup` of `TV(μ_V(·|ω), μ_V(·|ω'))` over boundary configurations
`ω, ω'` that differ only at `j`. This is S4 of `pressure-bound.md`; T5 is the
sub-step that would get S4 from single-link influence estimates.

## 2. Direct proof attempt and first failure

All inputs available today:

- the finite-state one-link estimate `su2_oneLink_tv_le`:
  `ε_{e,j}(b) ≤ tanh(12 b)`;
- the Haar statement with the same right-hand side, not proved;
- the abstract Lean interface: `C_{V,j}` and `DSh`, with
  `oneCubeEstimate_iff_exists_uniformAverageStep`;
- the negative forest-gauge toy and `blowupTuning` refutation;
- no construction of a cube conditional law from one-link kernels.

Attempt, in order:

1. **C1 (direct bound, single link).** Fix `e ∈ V`. Changing `j` changes at
   most the plaquettes containing both `e` and `j`; each term moves by at most
   `2`, so `|ΔS_e| ≤ 12 b`, and the one-link kernel `μ_e` moves by at most
   `tanh(12 b)`. **Status: proved only for the finite-state model; on paper
   for the SU(2) Haar kernel.** This is all the one-link estimate gives.
2. **C2 (interior contraction on `V`).** To pass from one-link kernels to the
   joint conditional law `μ_V`, compare `μ_V(·|ω)` and `μ_V(·|ω')` by
   sequential single-link resampling. Let `R_{e,e'}(b)` be the one-link
   influence of `e'` on `e`. A sufficient condition is a weighted row-sum
   contraction
   `sup_{e∈V} w_e^{-1} ∑_{e'∈V} R_{e,e'}(b) w_{e'} ≤ r < 1`
   for positive weights `w` and fixed `r < 1`. Then the path/Neumann series
   `∑_{m≥0} R^m` converges and bounds the cube influence by a sum over paths
   from the boundary link `j` to links in `V`.
   **Status: first failure.** Using only C1 for every edge of the link graph,
   each link has at most 18 neighbours sharing a plaquette, so the row sum is
   at most `18 tanh(12 b)`. This is greater than `1` for every relevant
   coupling (already at tiny `b`, and it tends to `18` as `b → ∞`). No `r < 1`
   follows. The failure is not a missing arithmetic estimate; it is the lack
   of a weak-coupling cube-contraction theorem. Gauge invariance does not fix
   it: fixing a boundary configuration fixes boundary holonomies, and the
   conditional law on `V` still depends on those holonomies through loops that
   touch the boundary.
3. **C3 (alternate route by partition-function ratio).** Compare the two cube
   partition functions `Z_V(ω)` and `Z_V(ω')`. The boundary links appear in
   boundary plaquettes; the ratio is bounded by `exp(b ∆S)`, which is again
   `exp(12 b · #boundary plaquettes)` and grows with `b`; integrating the
   difference does not produce a fixed `α < 1`. **Status: fails at the same
   point.**
4. **C4 (class sum).** Even if C2 held with a constant `r < 1`, summing over
   the boundary links in a residue class `c` would still require a class-level
   boundary cap `∑_{j∈c\V} C_{V,j} ≤ α N_n` with fixed `α < 1`. A per-link
   bound of size `tanh(12 b)` is not enough: it is not summable to a fixed
   `α` uniformly as `b → ∞`. **Status: fails independently.**

**First failing step: C2.** The single-link lane stops at the interior
contraction because `18 tanh(12 b) ≥ 1` along the tuning.

## 3. What extra input T5 really needs

T5 needs a new cube-level theorem, not another one-link lemma. Name it:

> **Lemma (Weak-coupling cube Dobrushin–Shlosman contraction, WC-DS).**
> Fix `d = 4`, `β_W ≥ β_0` (or the whole tuning range `β_W,k → ∞`), even
> `n ≥ 2`, `a > 0` with `n a ≤ ℓ` for one fixed `ℓ > 0`. Let `V_n` be the
> cube and let `R^{(n,β_W)}_{e,e'}` be the single-link Dobrushin influence
> matrix inside `V_n`, and let `B^{(n,β_W)}_{e,j}` be the boundary-to-link
> response from `j ∉ V_n` to `e ∈ V_n`. Suppose there are constants
> `r ∈ (0, 1)`, `κ ∈ (0, ∞)`, one fixed `α ∈ (0, 1)`, and positive weights
> `w_e` (`e ∈ V_n`) such that, uniformly in `n`, `β_W`, `a`:
> 1. **Interior contraction:**
>    `∑_{e'∈V_n} R^{(n,β_W)}_{e,e'} w_{e'} ≤ r w_e` for every `e ∈ V_n`;
> 2. **Boundary class cap:**
>    for every residue class `c`,
>    `∑_{j∈c\V_n} (1/(1-r)) ∑_{e∈V_n} w_e^{-1} B^{(n,β_W)}_{e,j}
>      ≤ α N_n`, with `N_n = (n/2)^4`.
>
> Then the path expansion gives
> `C_{V_n,j} ≤ (1/(1-r)) ∑_{e∈V_n} w_e^{-1} B^{(n,β_W)}_{e,j}`, and summing
> over `j ∈ c \ V_n` yields `∑_{j∈c\V_n} C_{V_n,j} ≤ α N_n`. With the scale
> condition `n_k a_k ≤ ℓ` this is S4 / `UniformAverageStep`, hence
> `OneCubeEstimate`.

The lemma has two independent missing parts: **L1 (interior contraction)**
and **L2 (boundary class cap)**. The small-cube bound test on `V_2`
(side 2) is in [wc-ds-small-cube.md](wc-ds-small-cube.md): it gives
`r = 9.000000` and direct class cap `6.000000` at `β_W = 2,4,8,16`, so the
one-link bound does not supply WC-DS. Neither is a consequence of the current
one-link estimate. L1 is the Dobrushin–Shlosman complete-analyticity style
input; L2 is the paper's gauge-invariant disorder/joint transverse-link
resampling input (pp. 34, 40–41). The constants are exactly the fixed
`α < 1`, `ℓ > 0` of `OneCubeEstimate`; `r` must be uniform in `β_W` and `n`.

## 4. Literature check

Search date: 2026-12-31. I searched for the named authors and for weak-coupling
Dobrushin/Dobrushin–Shlosman results for lattice gauge theories.

| Source | What it states | Applies to T5 / WC-DS as stated? | What would have to be formalised or proved |
|---|---|---|---|
| R. Bauerschmidt, T. Bodineau, B. Dagallier, *Stochastic dynamics and the Polchinski equation: An introduction*, Probab. Surveys 21 (2024) 200–290, arXiv:2307.07619 | Survey of a renormalisation-group / Polchinski-flow framework for log-Sobolev inequalities and stochastic dynamics of lattice spin systems with continuous spins on `ℝ^Λ`. | **No, not as stated.** It is not a lattice gauge theorem, gives no Wilson `SU(2)` link Gibbs kernel, no cube influence `C_{V,j}`, and no weak-coupling `β_W → ∞` constants. | Adapt the Polchinski-flow multiscale criterion to `SU(2)` link variables; prove its hypotheses (uniform free-energy/LSI bound or multiscale contraction) in the 4D weak-coupling tuning. This is a research programme, not a citation. |
| R. Bauerschmidt, B. Dagallier, *Log-Sobolev inequality for the `φ^4_2` and `φ^4_3` measures*, CPAM 77 (2024), arXiv:2202.02295; and *Log-Sobolev inequality for near critical Ising models*, CPAM 77 (2024); and R. Bauerschmidt, B. Dagallier, H. Weber, *Holley–Stroock uniqueness method for the `φ^4_2` dynamics*, arXiv:2504.08606 | Log-Sobolev inequalities and uniqueness for scalar `φ^4` / Ising spin systems and the `φ^4_2` SPDE. | **No, not as stated.** These are not gauge theories and do not prove a cube Dobrushin–Shlosman estimate. | Transfer only the general strategy (Polchinski/Polchinski-flow or Holley–Stroock uniqueness) to `SU(2)` link fields; every model-specific hypothesis and constant must be reproved. None supplies `r < 1` or L2. |
| Classical weak-coupling Dobrushin–Shlosman criteria: R. L. Dobrushin, *The description of a random field by means of conditional probabilities and conditions of its regularity* (1968); R. L. Dobrushin, S. B. Shlosman, *Constructive criterion for the uniqueness of Gibbs field* (1985) | General single-site Dobrushin uniqueness and finite-box complete-analyticity criteria. | **General criteria apply, but no verified instance.** They require checking the finite-box influence sums for the actual `SU(2)` Wilson measure, which is exactly WC-DS and is open at weak coupling. | Formalise the finite-box criterion in Lean (abstractly available in `CubeData`/`DSh` only), then verify its hypotheses for 4D `SU(2)` at weak coupling. The verification is the missing analytic theorem. |
| Hexagon/Bhattacharjee et al. papers, e.g. *One Cube Estimate Implies the Yang–Mills Mass Gap*, hexagon:2610.00341; *Mass Gap of Lattice Yang–Mills Theory up to the Dobrushin Ceiling*, hexagon:2610.00341v1/v6 (2026) | States `(D)` / the finite-box criterion as an open hypothesis; surveys single-link Dobrushin ceiling at `β_W < 2/9` in `d = 4`; states weak-coupling/intermediate regimes are open. | **No as a proof.** It is the closest source for the exact lemma T5 needs, but it states it as unproved, not as a theorem; single-link bounds stop at the Dobrushin ceiling. | Formalise the paper's finite-box criterion and its implied `D(n, α) ⇒ gap` chain; prove the missing `D`/WC-DS at weak coupling. No formalisation of the open analytic input exists there. |
| Recent forest-gauge / 3D weak-coupling papers found in the search (e.g. *Three-dimensional lattice Yang–Mills theory in a forest gauge*; *Mass Gap of Four-Dimensional Lattice Yang–Mills Theory in a Forest Gauge*) | Give Dobrushin or block results only in limited coupling ranges (`β_W < 1/3` or `4/7` in `d = 3`, etc.) and state the single-link ceiling; no uniform `β_W → ∞` 4D `SU(2)` cube estimate. | **No.** Different dimension/coupling range; concrete constants do not transfer to 4D weak-coupling tuning. | Any transfer would need the 4D block estimate L1 plus L2; none is proved there. |
| Unrefereed weak-coupling LSI / mass-gap preprints (e.g. ai.viXra:2602.0041, *Uniform Log-Sobolev Inequality and Mass Gap for Lattice Yang–Mills Theory*) | Explicitly conditional on tagged hypotheses (cross-scale derivative bound and Dobrushin-type contraction H-DOB); not peer-reviewed. | **Not usable as stated.** No proved 4D `SU(2)` cube contraction; the Dobrushin contraction is an assumption. | Identify whether its H-DOB implies L1/L2, then verify H-DOB; none is done. |

Bottom line of the check: **no found published result proves WC-DS or T5 as
stated for 4D `SU(2)` at weak coupling.** BBD and BD provide frameworks and
spin-system/SPDE theorems, not a gauge cube estimate. The literature agrees
with our failure: single-link Dobrushin methods stop at `β_W < 2/9` (and the
paper's own ceiling is `β_W < 1/3` in forest gauge), far from `β_W → ∞`.

## 5. Verdict (five lines or less)

The single-link lane is not live through T5: the first comparison step needs
`18 tanh(12 β_W) < 1`, which is false along `β_W → ∞`, and no cited paper
proves the cube theorem WC-DS.
T5 is only live if one treats WC-DS (L1 contraction plus L2 boundary cap) as
a new research target; the cheapest test is a small physical cube with block
averaging, not more one-link lemmas.
If WC-DS fails in the forest gauge at the same constants, the cheapest
replacement is the Anaxia route already in `pressure-bound.md`: prove the
first-strip `D^rest` bound beyond `β = 0.3626` (explicit target
`≤ 2.4026·10^{-3}` per link on `1/3 < β ≤ 0.39`).
Cheapest next step: test L1 on the smallest non-trivial cube (block-averaged
variables) and record pass/fail; do not add another one-link sub-lemma.
