# Attack on the joint-resampling gap

Date: 2026-12-25. Source: hexagon:2610.00341v3 §X.G item (D), p. 34, and
pp. 40–41. **No proof of the Clay problem is complete.** This note attacks
`exists_jointResamplingPlan_of_wilson_tuning` in `lean/GapNext/OneCube.lean`.

## 1. What the plan must supply, field by field

The target statement asks for `P : JointResamplingPlan F` and
`UniformAverageStep F P` using only `hW : IsWilsonTuning F`. `IsWilsonTuning F`
says only `∃ βW, (∀ k, β k = βW k / 4) ∧ (∀ k, 0 ≤ βW k)`. It says nothing about
the Gibbs measure, a joint law, or the relation between `β`, `n`, and `a`.

| Field | What it requires | Can `IsWilsonTuning F` build it? |
|---|---|---|
| `budget k j` | an averaged allowance for each boundary link `j` | yes, set `budget k j = C_{V,j}` (`canonicalJointResamplingPlan`) |
| `budget_nonneg` | `0 ≤ budget k j` | yes, from `CubeData.C_nonneg` |
| `resampling_bound k j` | `C_{V,j} ≤ budget k j` | yes, by `le_rfl` for the canonical budget |
| fixed `α < 1` in `UniformAverageStep` | uniform class-average bound `∑_{j∈c\V} C_{V,j} ≤ α N_{n_k}` | **no**: needs the SU(2) Wilson Gibbs measure, joint transverse-link coupling, and gauge-fixed disorder (pp. 34, 40–41) |
| fixed `ℓ > 0` in `UniformAverageStep` | scale control `n_k a_k ≤ ℓ` for all `k` | **no**: `IsWilsonTuning F` does not link `n_k`, `a_k`, or `β_k`; see `blowupTuning` |
| joint law dependence | paired samples of boundary configurations through each `C_{V,j}` | **not formalized**: `TuningFamily` has no probability space, Gibbs specification, or conditional kernels |

So the plan fields are vacuous; the only content is the uniform average. The
honest answer is that this content needs an extra hypothesis or a full Wilson
measure construction. It is not a consequence of `IsWilsonTuning F`.

## 2. What the kernel accepts

All statements below are proved with no `sorry`:

- `canonicalJointResamplingPlan F` and `exists_jointResamplingPlan_fields F`:
  every tuning has a plan when `budget = C`.
- `oneCubeEstimate_iff_exists_uniformAverageStep F`:
  `OneCubeEstimate F ↔ ∃ P, UniformAverageStep F P`. Since the plan is
  canonical, this reduces the missing step exactly to the uniform class bound
  plus `n_k a_k ≤ ℓ`.
- `oneCubeEstimate_of_joint_resampling`: a plan plus its uniform average step
  gives `OneCubeEstimate`; `classInfluence_le_budget_sum` is the deterministic
  budget-to-class-sum step.
- `oneCubeEstimate_of_wilson_tuning (F) (hW) (hU)`: conditional theorem with
  `hU : ∃ P, UniformAverageStep F P`; no sorry. The missing analytic input is
  the explicit hypothesis `hU`.

The statement `∀ F, IsWilsonTuning F → ∃ P, UniformAverageStep F P` is **false**
and is replaced by a conditional theorem plus the refutation below.

## 3. Refutation witness (small case)

Define `blowupTuning` with `a k = 1/(k+1)`, `β k = k`, `n k = 2(k+1)²`, and
`zeroCubeData` (`C = 0`, one class). Then `βW k = 4k ≥ 0` gives
`IsWilsonTuning blowupTuning` (`blowupTuning_isWilson`), but

```text
n_k a_k = 2 (k + 1)  ->  ∞.
```

Hence no fixed `ℓ > 0` satisfies `n_k a_k ≤ ℓ` for every `k`
(`blowupTuning_no_scale_bound`). Consequently `OneCubeEstimate blowupTuning`
fails (`blowupTuning_not_OneCubeEstimate`), and no plan has
`UniformAverageStep` (`blowupTuning_not_exists_uniformAverageStep`). The old
general claim fails on this witness
(`not_forall_exists_jointResamplingPlan_of_wilson_tuning`).

**Verdict: the old general step fails.** The failure here is scale blow-up, not
the class average; a second obstruction for the class average is the forest
toy in `report/forest-gauge.md`. The actual SU(2) uniform bound remains open.

## 4. Exact gap and next try

The missing hypothesis is the joint-resampling uniform average: a probability
space for the SU(2) Wilson Gibbs specification, a coupling of samples that
differ at each boundary link `j`, and its uniform class-average bound with
fixed `α < 1` and `n_k a_k ≤ ℓ`. Next try: formalize one finite-scale joint
coupling and prove a uniform class-average bound for a concrete restricted
model (e.g. a massive Gaussian gauge-fixed toy), then compare its constants
with the SU(2) requirement.
