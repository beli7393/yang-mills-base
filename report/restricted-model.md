# Restricted model with a proved uniform class-average bound

Date: 2026-12-25. Source target: hexagon:2610.00341v3 §X.G item (D), p. 34, and
pp. 40–41. **No proof of the Clay problem is complete.** This model proves
`UniformAverageStep` and `OneCubeEstimate` for one finite restricted model.
It is not SU(2) Yang–Mills.

## Model

Take the smallest coupled model with two boundary links. The cube side is
fixed at `n = 2`, so `Ntrans 2 = ((2)/2)^4 = 1`. The joint law is on two binary
transverse links `(x, y) ∈ {0,1}²` with Gibbs weights

```text
w(0,0) = 2,  w(1,1) = 2,  w(0,1) = 1,  w(1,0) = 1,   Z = 6.
```

The links are really coupled: `P(Y=1 | X=1) = 2/3` and
`P(Y=1 | X=0) = 1/3`. With equal weight `a = 2` and unequal weight `b = 1`,
the conditional influence is `(a - b)/(a + b) = 1/3`. Both boundary links are
in class `0`; their class sum is `K_0 = 1/3 + 1/3 = 2/3`.

The tuning is `n_k = 2`, `a_k = 1/(k+1)`, `β_k = k`, and the same finite law
is used at every `k`. It is a Wilson tuning by `βW_k = 4k ≥ 0`.

## Explicit constants

| Constant | Value | Check |
|---|---|---|
| cube side `n_k` | `2` | even, `n_k ≥ 2` |
| `Ntrans (n_k)` | `1` | `((2)/2)^4 = 1` |
| weights `(a, b)` | `(2, 1)` | `Z = 6`; `P(0,1)=P(1,0)=1/6` |
| per-link influence `C_{V,j}` | `(2-1)/(2+1) = 1/3` | coupling is present: independent weights give `0` |
| class sum `K_0` | `2/3` | `2 · 1/3` |
| `α` | `2/3` | `0 < α < 1` and `K_0 = (2/3) Ntrans 2` |
| `ℓ` | `2` | `n_k a_k = 2/(k+1) ≤ 2` for every `k` |

Lean proves `pairZ_eq`, `pairProb_mismatch`, `pairProb_equal`,
`pairInfluence_two_one`, `restricted_class_sum_le`,
`restricted_uniformAverageStep`, and `restricted_OneCubeEstimate` in
`lean/GapNext/RestrictedModel.lean`, all with no `sorry`. The bound is
`K_0 = 2(a-b)/(a+b) ≤ (2/3) Ntrans 2` at `(a,b)=(2,1)`.

**Build:** success in GitHub Actions run
[51732661767](https://github.com/beli7393/yang-mills-base/actions/runs/51732661767)
on remote commit `dc74f4fdbacf40b0c5b984262c9771a46304ce06` (target
`beli7393/yang-mills-base@dc74f4f…#lean`): `lake build` exit 0 in 16.2 s
(8,478 jobs), artifact `lean-audit-merged-51732661767`. Scan: **5 Lean
files, 731 lines, `sorry=0`, `admit=0`, `axiom decl=0`**. The file
`GapNext.RestrictedModel` built with no warning; the earlier restricted-model
runs failed only in arithmetic proof-script lines of the new lemma.

## Comparison with the SU(2) requirement

| Item | Restricted model | SU(2) Wilson requirement | Gap |
|---|---|---|---|
| cube side / volume | `n_k = 2` fixed | even `n_k`, scale control `n_k a_k ≤ ℓ`, and `n_k` grows with `β` (p. 40) | model has no growing cube or thermodynamic limit |
| Gibbs weight | two-state pair, weights `(2,1)` | SU(2) plaquette and Wilson Gibbs specification at `β_W = 4β_k → ∞` | model is not gauge theory and its data do not depend on `β_k` |
| `C_{V,j}` | `(2-1)/(2+1) = 1/3` | boundary influence of the gauge-fixed SU(2) conditional law | gauge-fixed disorder is not constructed (pp. 37, 40) |
| class average | `K_0 = 2/3 ≤ (2/3) Ntrans 2` | `K_c ≤ α N_n` with fixed `α < 1` uniformly in `k` | need a joint transverse-link coupling for SU(2) with uniform constants (p. 41) |
| `α` | `2/3` | fixed `α < 1` independent of `k`; forest gauge fails at `t=0` | model `α` is not linked to weak coupling `β → ∞` |
| `ℓ` | `2` | fixed `ℓ > 0` with `n_k a_k ≤ ℓ` | `IsWilsonTuning` alone does not give `ℓ`; see `blowupTuning` |
| conclusion | `UniformAverageStep` and `OneCubeEstimate` proved | same for the actual SU(2) Wilson measure | open |

## What must hold to close the gap

1. Build the SU(2) Wilson Gibbs specification and a joint transverse-link
   coupling on the cube at every scale `k`.
2. Prove the class-average bound `K_c ≤ α N_n` with one fixed `α < 1`
   uniformly in `k`, not a model-specific constant `2/3` for fixed `n = 2`.
3. Prove scale control `n_k a_k ≤ ℓ` for the chosen `n_k` along `β → ∞`.
4. Show the SU(2) gauge-fixed disorder estimate, or show failure and move to
   block-averaged variables (p. 34).

## Verdict

**The restricted-model bound is proved with explicit rational constants
`α = 2/3` and `ℓ = 2`; the SU(2) requirement is not met.** The model shows
the abstract reduction and joint-coupling bookkeeping are consistent. It gives
no bound for the actual SU(2) Wilson measure; `hU` remains open there.
