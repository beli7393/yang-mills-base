# The one-link averaged Dobrushin bound (`UniformAverageStep`)

Date: 2026-12-31. Status: **not proved for the SU(2) Wilson measure**. This
report states the target exactly, gives the formal statement and a checked
one-dimensional estimate in Lean with no `sorry`, and marks every step of the
remaining sketch. It feeds step **S4** (and S3) of
[pressure-bound.md](pressure-bound.md).

## 1. Exact statement

### 1.1 SU(2) Wilson Gibbs specification on one link

Let `Λ_T = (ℤ/(2T)ℤ)^3 × (ℤ/Tℤ)` be the four-dimensional periodic torus, or
use the infinite lattice `ℤ^4`. A configuration assigns a link variable
`U_e ∈ SU(2)` to every directed link `e`; the reference measure is the product
of normalised Haar measure `dU_e` on `SU(2)`.

With the project convention `b = β_W ≥ 0` (the Hexagon paper writes
`β = β_W / 4`), the Wilson action is

```text
S_b(U) = b ∑_{p} (1 - (1/2) Re tr U_p),
```

where `U_p` is the product of the four link variables around a plaquette `p`
(with inverse for the reversed orientation). For a fixed link `e` and fixed
neighbouring links `η` (the links in the 6 plaquettes that contain `e`), the
one-link conditional Gibbs kernel is

```text
μ_{e,η}(dU_e) = exp(-S_b(U_e, η)) dU_e / Z_{e,η}(b),
Z_{e,η}(b) = ∫_{SU(2)} exp(-S_b(U, η)) dU.
```

Here `S_b(U_e, η) = b ∑_{p ∋ e} (1 - (1/2) Re tr U_p)`. The kernel is the
one-link marginal of the finite-volume SU(2) Wilson Gibbs specification.

### 1.2 Norm used for influence

Influence is measured by the **total-variation distance**

```text
TV(μ, ν) = sup_{|f| ≤ 1} |∫ f d(μ - ν)| = (1/2) ∫ |dμ/dν - 1| dν.
```

The Dobrushin influence coefficient of a boundary link `j ∉ V` on a cube `V`
is

```text
C_{V,j} = sup { TV( μ_V(· | ω), μ_V(· | ω') ) :
               ω, ω' agree outside j and differ only at j },
```

where `μ_V(· | ω)` is the conditional law on the links inside `V`. For the
single-link kernel, the corresponding coefficient is

```text
ε_{e,j}(b) = sup { TV( μ_{e,η}, μ_{e,η'} ) : η, η' differ only at link j }.
```

No Kantorovich/Wasserstein norm is used.

### 1.3 Averaging over neighbouring links

Let a continuum tuning be fixed: lattice spacing `a_k > 0` with `a_k → 0`,
coupling `β_W,k ≥ 0` with `β_W,k → ∞`, even cube side `n_k ≥ 2`, and a fixed
physical scale bound. For each scale `k`, cube `V_k` of side `n_k`, outside
links `j ∈ A \ V_k`, and each of the 64 residue classes `c ∈ Fin 64` modulo
`2ℤ^4`, define the class sum

```text
K_{k,c} = ∑_{j ∈ c \ V_k} C_{V_k,j}.
```

The **one-link averaged Dobrushin bound** asks for nonnegative weights
`B_{k,j}`, built from the one-link conditional kernels and averaged (summed)
over the neighbouring boundary links `j` in each class, such that

```text
C_{V_k,j} ≤ B_{k,j}            for every k and every j ∈ A \ V_k,
K^B_{k,c} = ∑_{j ∈ c \ V_k} B_{k,j} ≤ α (n_k/2)^4 = α N_{n_k}
                                for every k and every c : Fin 64,
n_k a_k ≤ ℓ                     for every k,
```

with **one fixed `α ∈ (0, 1)` and one fixed `ℓ > 0`**. Equivalently, the
averaged influence per class is at most `α N_{n_k}`, where `N_{n_k} = (n_k/2)^4`
is the number of translates of the cube that contain a given active link.

### 1.4 Constant and uniformity

- The constants `α < 1` and `ℓ > 0` must be chosen once and for all.
- They must not depend on the scale `k`, the lattice spacing `a_k`, the cube
  side `n_k`, or the coupling `β_W,k`.
- **Beta range:** the bound must hold along the whole continuum tuning
  `β_W,k → ∞` (in Hexagon coupling `β = β_W/4 → ∞`), not only in the
  strong-coupling window `β_W < 2/9` or `β_W < 1/3`. A bound of the form
  `K^B_{k,c} ≤ g(β_W,k) N_{n_k}` with `g(β_W) → ∞` is **not** the uniform
  bound.
- **Spacing range:** `a_k → 0` with `n_k a_k ≤ ℓ` fixed; `ℓ` must not shrink
  with `k`. (A scaling `n_k a_k → ∞` is refuted in Lean by `blowupTuning`.)

For the one-link kernel alone, the natural one-link influence bound is
`ε_{e,j}(b) ≤ g(b)` with `g(b) ~ 12 b` at large `b`; see §3.2.

## 2. Formal statement in Lean

File [`lean/GapNext/UniformAverage.lean`](../lean/GapNext/UniformAverage.lean)
imports `GapNext.OneCube` and builds the formal statement in the existing
abstract set-up. Key declarations:

```lean
structure OneLinkBudget (F : TuningFamily) where
  budget : ∀ k, (F.data k).Link → ℝ
  budget_nonneg : ∀ k j, 0 ≤ budget k j

def OneLinkAveragedDobrushin (F : TuningFamily) (α ℓ : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < ℓ ∧
    ∃ B : OneLinkBudget F,
      (∀ k (j : (F.data k).Link), j ∈ (F.data k).out →
        (F.data k).C j ≤ B.budget k j) ∧
      (∀ k (c : Fin 64),
        (∑ j ∈ (F.data k).out.filter
          (fun j => (F.data k).classOf j = c), B.budget k j) ≤
          α * Ntrans (F.n k)) ∧
      (∀ k, (F.n k : ℝ) * F.a k ≤ ℓ)
```

The file proves, with no `sorry`:

- `exists_uniformAverageStep_iff_oneLinkAveragedDobrushin (F)`:
  `(∃ P, UniformAverageStep F P) ↔ ∃ α ℓ, OneLinkAveragedDobrushin F α ℓ`.
- `oneCubeEstimate_of_oneLinkAveragedDobrushin`: the predicate implies
  `OneCubeEstimate F` through `oneCubeEstimate_of_joint_resampling`.
- `uniformAverageStep_of_oneLink`, `oneLinkAveragedDobrushin_of_uniformAverageStep`:
  the two directions of the interface.

These are formal identities about the existing abstract `TuningFamily`. They
do **not** construct the SU(2) Gibbs specification or prove its budget.

**Build check (2026-12-31):** `lake build GapNext.UniformAverage` in `lean/`
finished with exit 0 (`1918 jobs`), compiling `GapNext.OneCube` and
`GapNext.UniformAverage`. The target file contains no `sorry`, `admit` or
`axiom` declaration. To keep the local build within memory, the `import
Mathlib` line of `OneCube.lean` was replaced by its minimal Mathlib imports;
no statement or proof changed. The `.lake` build folder was deleted after the
build.

## 3. Checked one-dimensional estimate and proof sketch

### 3.1 What is proved in Lean (checked, no sorry)

The finite-state density-ratio estimate is proved in
`lean/GapNext/UniformAverage.lean`:

- `abs_sub_le_of_mul_bounds`: for `p, q ≥ 0` with `p ≤ E q`, `q ≤ E p` and
  `E ≥ 1`, `|p - q| ≤ (E - 1)/(E + 1) * (p + q)`.
- `gibbs_tv_le`: for positive finite weights `w₀, w₁` on a finite nonempty
  state space with `exp(-D) ≤ w₁/w₀ ≤ exp(D)` pointwise,
  `TV(probOf w₀, probOf w₁) ≤ (exp(2D) - 1)/(exp(2D) + 1)`.
- `oneLink_gibbs_tv_le`: if the single-link action changes by at most `D ≥ 0`
  when one neighbour link changes, the conditional Gibbs laws differ by at
  most `(exp(2D) - 1)/(exp(2D) + 1)` in total variation.
- `su2_oneLink_tv_le`: with the SU(2) one-link oscillation bound
  `su2OneLinkOscillation β_W = 12 β_W`, the bound is
  `(exp(24 β_W) - 1)/(exp(24 β_W) + 1) = tanh(12 β_W)`.

This is the checked one-dimensional estimate. It is a finite-state
density-ratio lemma; it is **not** the averaged class bound for the 4D SU(2)
Gibbs measure, and its `β_W`-dependent right-hand side is not uniform as
`β_W → ∞`.

### 3.2 Sketch of the remaining analytic bound, step by step

| Step | Statement | Status | Evidence / reason |
|---|---|---|---|
| T1 | Formal interface: `OneLinkAveragedDobrushin F α ℓ` is equivalent to `∃ P, UniformAverageStep F P`, and implies `OneCubeEstimate F`. | **Proven in Lean** | `exists_uniformAverageStep_iff_oneLinkAveragedDobrushin`, `oneCubeEstimate_of_oneLinkAveragedDobrushin`; `lake build GapNext.UniformAverage` exit 0, no `sorry`. |
| T2 | Finite-state log-density ratio estimate: ratio in `[e^{-D}, e^D]` gives `TV ≤ (e^{2D}-1)/(e^{2D}+1)`. | **Proven in Lean** | `gibbs_tv_le`, `abs_sub_le_of_mul_bounds`; elementary, no `sorry`. |
| T3 | SU(2) one-link action oscillation: a link lies in 6 plaquettes in 4D, each plaquette term `1 - (1/2) Re tr U_p` lies in `[0,2]`, so changing one neighbour changes `S_b` by at most `12 b`. | **Proven in Lean as the conditional hypothesis** (`su2_oneLink_tv_le` assumes the oscillation bound); the 6 × 2 count itself is a paper-level arithmetic check, **unproven in Lean**. | The conditional theorem `su2_oneLink_tv_le` is checked. A concrete SU(2) Haar-measure model is not constructed. |
| T4 | Continuous SU(2) version: replace finite sums by Haar integrals on `SU(2)` and prove the same density-ratio TV bound. | **Unproven in Lean** | Only the finite-state version is checked; no Mathlib SU(2) Haar Gibbs kernel is built here. The analytic inequality is standard, but unformalised. |
| T5 | Cube influence from the one-link kernel: bound `C_{V,j}` by a sum/average of one-link coefficients `ε_{e,j}(b) ≤ tanh(12b)` over links `e ∈ V` affected by `j`. | **Unproven** | Requires Dobrushin comparison over chains of links in the cube; a single-link conditional kernel does not control the influence of `j` on the whole cube. The paper (Prop. 77, p. 41) states single-line conditional-law bounds alone are no better than `e^{-b/1280}` and cannot give `(D)` along the tuning. |
| T6 | Uniform class sum: for one fixed `α < 1`, `∑_{j∈c\V_k} B_{k,j} ≤ α N_{n_k}` for all `k` as `β_W,k → ∞`. | **Unproven; no route from the checked one-link bound** | The checked one-link estimate gives `~ 12 β_W`, which grows with `β_W`; it cannot yield a fixed `α < 1` at all scales. The paper says gauge-fixed disorder at a fixed physical scale and joint transverse-link resampling are needed (pp. 34, 40–41); those are **unrefereed** paper claims. |
| T7 | Scale control `n_k a_k ≤ ℓ` for the actual tuning. | **Unproven as a consequence of `IsWilsonTuning`**; **refutation is proven in Lean** | `blowupTuning_not_exists_uniformAverageStep` shows `IsWilsonTuning` alone does not give it. It is kept as an explicit field of `OneLinkAveragedDobrushin`. |
| T8 | Compose T5–T7 into `OneCubeEstimate F`. | **Proven conditional in Lean** | T1; once the analytic budget exists, no new arithmetic is needed. |

## 4. Which step this feeds in `pressure-bound.md`

This bound is exactly **S4** in
[pressure-bound.md](pressure-bound.md) §3.2, fed by **S3** (the weak-coupling
single-link influence bound). Under the canonical-plan equivalence
`oneCubeEstimate_iff_exists_uniformAverageStep`, proving
`OneLinkAveragedDobrushin F α ℓ` for the actual SU(2) Wilson measure closes
S4 and hence S5 (`OneCubeEstimate F`).

**It does not compose with the checked estimate today.** There are two exact
reasons:

1. The single-link estimate has right-hand side `tanh(12 β_W) ~ 12 β_W`, which
   is not bounded uniformly for `β_W,k → ∞`. A fixed `α < 1` cannot follow
   from it by summation.
2. A one-link conditional kernel only gives local influence. Passing to the
   conditional law on the cube `V_k` needs a Dobrushin comparison over the
   links inside `V_k` (chains/paths through the cube), which is not formalised
   and which the paper says is insufficient for `(D)` (Prop. 77, p. 41).
   The bound must therefore keep a joint transverse-link coupling or small
   exterior probability (unrefereed paper claims, pp. 40–41).

Step S4 in `pressure-bound.md` and the next-step list in
[gaps-next.md](gaps-next.md) are updated to record this status.

## 5. Verdict and next sub-lemma

- **Proved:** the formal interface T1 and the finite-state one-link estimate
  T2–T3 (conditional SU(2) version) in `lean/GapNext/UniformAverage.lean`,
  with no `sorry`. The Lean file builds.
- **Not proved:** the uniform one-link averaged Dobrushin bound for the 4D
  SU(2) Wilson Gibbs specification (T4–T7). So `UniformAverageStep` and
  `OneCubeEstimate` remain open.
- **Next sub-lemma:** prove the continuous-Haar SU(2) one-link bound (T4) and
  then the **cube comparison step T5**: bound `C_{V_k,j}` by the averaged
  one-link influence of `j` over the boundary plaquettes, uniformly in the
  boundary configuration. If T5 cannot be made uniform in `β_W`, replace it
  by the joint transverse-link resampling bound of the paper (pp. 40–41).
