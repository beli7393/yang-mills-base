# One-box pressure bound `(P)` and `OneCubeEstimate`

Date: 2026-12-31. Status: **not proved**. This report states the bound,
records the repository search, gives the sharpest attempt, and names the first
failing step. Existing Lean files build with no `sorry`. They prove reductions
and conditional theorems only. They do not prove the analytic bound.

## 1. Exact statement

There are two forms of the same gate. Anaxia uses a pressure bound `(P)` on a
fixed physical box. The Hexagon paper uses a Dobrushin--Shlosman one-cube
estimate `D(n, α)`. Both must hold with constants that do not depend on the
lattice spacing or on the scale.

### 1.1 Coupling convention

Anaxia writes `b` for the Wilson coupling `β_W`. The Hexagon paper writes
`β = β_W / 4`. The project follows this in `IsWilsonTuning`
(`lean/GapNext/OneCube.lean`): `F.β k = βW k / 4`.

Thus the Anaxia base window `0 ≤ b ≤ 1/3` is `0 ≤ β_W ≤ 1/3`. In Hexagon
coupling this is `0 ≤ β ≤ 1/12`. The Anaxia strong-coupling Dobrushin range is
`β_W < 2/9` (`YangMills/StrongCoupling/Thresholds.lean`). Along a continuum
tuning `β_W → ∞`, so `β → ∞` too.

### 1.2 Anaxia pressure bound `(P)`

Let `Λ_T = (ℤ/(2T)ℤ)^3 × (ℤ/Tℤ)` be the four-dimensional periodic torus of
size `(2T)^3 × T`. Let `Z(b)` be its SU(2) Wilson partition function at
coupling `b = β_W`. Let `λ_0(b)` be the top eigenvalue of the temporal
transfer matrix on the spatial volume `(2T)^3`. Define the normalised thermal
pressure of the box by

```text
X(T; b) = log Z_{(2T)^3 × T}(b) - T log λ_0(b).
```

This is the pressure used by Anaxia. It is nonnegative and continuous in `b`.
Its Lipschitz constant in `b` is at most `48 T^4` (the plaquette count of
`(2T)^3 × T`; see `YangMills/GlobalScales.lean`, lines 111--121).

**Base box certificate `(C)`.** With `T_* = 1012` and
`x_* = 1/28684`, the target is

```text
X(1012; b) ≤ x_*   for all b with 0 ≤ b ≤ 1/3.
```

The lattice is the fixed box `(2T_*)^3 × T_* = 2024^3 × 1012`.
Anaxia's true threshold is
`log(2 / (1 + exp(-1/14341)))`, and `YangMills/StarCert.lean` proves
`1/28684 ≤ log(2 / (1 + exp(-1/14341)))`. So `1/28684` is a valid
(slightly stronger) numerical target.

**Continuum pressure bound `(P)`.** Fix one physical box size `t_0 > 0` and
one number `x_* ≤ 1/28684`. Take a continuum tuning

```text
a_k → 0,   b_k = β_W,k → ∞,   T_k a_k = t_0
```

(or `T_k a_k ≤ ℓ` for one fixed `ℓ > 0`), where `a_k` is the lattice spacing.
Then `(P)` is the statement

```text
X(T_k; b_k) ≤ x_*   for every scale k.
```

**Uniformity.** The same `x_*` and the same physical box size `t_0` (or `ℓ`)
must work for every `k`. They must not depend on `a_k`, `b_k`, or `T_k`. A
bound `X(T_k; b_k) ≤ x_k` with `x_k → 0`, or with a constant that changes with
`k`, is not `(P)`.

The paper states that `(P)` is equivalent to a finite-volume mass gap
uniformly in the lattice spacing (`(E_D)`). This equivalence is a paper claim,
not a Lean theorem.

**Lean form.** `lean/GapNext/OneBox.lean` encodes the base window:
`boxSide = 1012`, `betaTop = 1/3`, `xStar = 1/28684`,
`BaseBoxCertificate X`, and the conditional theorem
`onebox_pressure_bound : OneBoxOneCubeBound X ψ → StarBoundOK ψ →
BaseBoxCertificate X`. This covers `(C)`. It does not state `(P)` as a
function of spacing. Anaxia's `YangMills/OneBox.lean` proves the abstract
reduction from `(C)` and an endpoint condition to the large-box pressure
bound.

### 1.3 Hexagon one-cube estimate `OneCubeEstimate`

This is the version in `lean/GapNext/OneCube.lean`. Source:
hexagon:2610.00341v3, Section X, Definition 42, Theorem 43, Theorem 45, and
Section X.G item (D), p. 34.

For an even cube side `n ≥ 2`, let `V` be a cube of side `n` in the lattice
and let `A \ V` be the set of links outside `V`. The boundary links split into
`64` residue classes modulo `2ℤ^4`. Write

```text
N_n = (n/2)^4,
C_{V,j} = boundary influence coefficient at boundary link j (Definition 42),
K_c = ∑_{j ∈ c \ V} C_{V,j}  for each class c in Fin 64.
```

Here `C_{V,j}` is the Dobrushin influence coefficient: the supremum over
boundary configurations that differ only at link `j` of the change in the
conditional law on `V`. The exact Lean abstraction is `CubeData n`.

The cube condition `D(n, α)` is

```text
D(n, α) :  ∀ c : Fin 64,  K_c ≤ α N_n = α (n/2)^4.
```

A continuum tuning `F : TuningFamily` has:

- `a k > 0`, `a k → 0`;
- `β k = β_W,k / 4`, `β k → ∞`;
- `n k ≥ 2` and `Even (n k)`;
- data `F.data k : CubeData (n k)` at each scale.

The estimate is

```text
OneCubeEstimate F :
  ∃ α ℓ, 0 < α ∧ α < 1 ∧ 0 < ℓ ∧
    ∀ k, D(n_k, α) ∧ (n_k : ℝ) * a_k ≤ ℓ.
```

**Uniformity.** The constants `α < 1` and `ℓ > 0` are fixed once and for all.
They must not depend on `k`. The product `n_k a_k` is the physical cube side,
and it is bounded by the fixed `ℓ`. The Lean theorem
`oneCubeEstimate_iff_exists_uniformAverageStep` proves that this is equivalent
to a fixed uniform class average with a budget that dominates every `C_{V,j}`.
The file also proves:

- `oneCubeEstimate_of_uniform_bounds`;
- `strong_coupling_DSh` (conditional arithmetic for Proposition 68);
- `oneCubeEstimate_of_wilson_tuning (F) (hW) (hU)`;
- `blowupTuning_not_OneCubeEstimate` (refutes `IsWilsonTuning` alone).

**Relation to `(P)`.** Both are forms of the same missing estimate. The Hexagon
paper states that `D(n, α)` implies the uniform lattice gap and then the
continuum gap. Anaxia states that `(P)` implies the gap through its one-box
reduction. No Lean theorem in this project proves `(P) ↔ OneCubeEstimate`.
The transfer from one form to the other is unrefereed paper mathematics.

## 2. Search of existing repositories

Search date: 2026-12-31. I searched the local project and shallow clones of the
audited repositories for `OneCubeEstimate`, `DSh`, `one-cube`, `pressure
bound`, `Dobrushin`, `Shlosman`, `C_{V,j}`, `28684`, `4097`, `1012`, `2024`,
and the strong-coupling formulas. Clones were removed after the search except
the Anaxia clone used for file inspection. Observed heads can differ from the
2026-12-31 audit heads when a default branch moved.

| Repository / file | Hit | Reuse | Why |
|---|---|---|---|
| Local `lean/GapNext/OneCube.lean` (``OneCubeEstimate`, `CubeData`, `DSh`, `strong_coupling_DSh`, `UniformAverageStep`) | Exact Hexagon statement and conditional reductions | **Reusable as is** for the statement and reductions; **not usable** as a proof of `D` | The file is abstract. It has no SU(2) Gibbs specification, no probability space, and no analytic influence bound. It builds with 0 `sorry`. |
| Local `lean/GapNext/OneBox.lean` (`BaseBoxCertificate`, `onebox_pressure_bound`) | Base-box target `X(1012;b) ≤ 1/28684` | **Reusable as is** for the reduction; **not usable** as a proof of `(P)` | It proves only transitivity from two hypotheses. |
| Local `lean/GapNext/ForestGauge.lean` (`forestToy_fails_DSh`) | Small-lattice forest-gauge toy | **Not usable** as a positive bound; useful negative test | It shows `D(2, α)` fails for every `α < 1` in the massless Gaussian forest-gauge toy. It is not the full SU(2) Wilson theory. |
| Anaxia `4Y-M` @ `fe2b9ee`, `YangMills/OneBox.lean` | Abstract one-box reduction `onebox_gap` | **Reusable with work** | It consumes the base certificate and endpoint condition. It does not prove `(P)` or `(C)` for the actual pressure. |
| Anaxia `YangMills/StarCert.lean`, `YangMills/StarDecimation.lean` | `starBound_third`, `xstar_lower`, `certificate_third`, `datum_gaps` | **Reusable with work** | Exact rational arithmetic for `1/28684` and the base box on `0 ≤ b ≤ 1/3`, plus star-decimation constants. The analytic steps `X ≤ ψ` and the star-bound estimate are hypotheses or paper arguments, not Lean proofs of `(P)`. |
| Anaxia `YangMills/StrongCoupling/Thresholds.lean`, `GaugeFix.lean`, `CubeOpen.lean`, `DobrushinComparison.lean` | Strong-coupling Dobrushin row sum; threshold `β_W < 2/9`; cube perturbation arithmetic | **Reusable with work** (strong coupling only) | These give local Dobrushin bounds and finite arithmetic at small `β_W`. They do not reach weak coupling `β_W → ∞`. `CubeOpen.lean` explicitly leaves the analytic Kantorovich/loop steps unformalized. |
| Anaxia `YangMills/RefinementBound.lean`, `OrbitBound.lean`, `FractionalSteps.lean`, `TwoDoublings.lean`, `GlobalScales.lean`, `ClosureConjecture.lean`, `BaseBox.lean`, `LongBaseBox.lean` | `(R) ⇒ (P)`, `(A) ⇒ (P)`, certified rows up to `β_W = 0.3626` | **Reusable with work** | They prove conditional telescoping and exact row arithmetic. The inputs `(R)` and `(A)` are not proved on the whole first strip or beyond. Beyond `β_W = 0.3626`, `D^rest` is not bounded (README line 206). |
| Anaxia `YangMills/QuasiLeeYang.lean`, `YangMills/OneCube/*.lean` | Auxiliary zero-free bounds, constants L1--L16, finite surface integrals | **Not usable** as is | They check auxiliary constants and finite algebra. They do not prove the uniform `D(n, α)` or `(P)`. |
| Anaxia README | Explicitly states `(P)` is given and `D^rest` beyond `β = 0.3626` is open | **Not usable** as proof | Confirms the gap. |
| `mrdouglasny/lgt` @ `b8793cc` | `LGT/MassGap/StrongCoupling.lean`, `LGT/Bridge/TensorDobrushin.lean` | **Not usable** | Proves a strong-coupling finite-volume mass gap for `U(n)` only. No pressure bound, no one-cube estimate at weak coupling, no continuum limit. |
| `umpolungfish/yang-mills-lean4` @ `2ed345d` | `Imscribing/YangMills/StrongCouplingDobrushin.lean`, `WeldSpectralBlock.lean` | **Not usable** | Strong-coupling Dobrushin row sum `18(1 - exp(-12β)) < 1`. Not the Hexagon `D(n, α)` at weak coupling. |
| `MathPhysics/4D_Wilson_Loop_RG` (shallow observed `b6b0a3c`; audited `e7de53d`) | Names `one-cube` for RG/Green-function locality; `RetainedBaseBoxGaugeAt` | **Not usable** | "One-cube" means a local RG cube estimate, not the Dobrushin--Shlosman class sum. No `D(n, α)`, no `(P)`. The build timed out and has open `sorry`s in the audit. |
| `lluiseriksson/THE-ERIKSSON-PROGRAMME` (shallow observed `5fd8715`; audited `e3ba9e6`) | Dobrushin contraction arithmetic and strong-coupling basin; `YM148` Dobrushin--Shlosman conservation defect certificate | **Not usable** | Arithmetic identities and local/strong-coupling certificates. No uniform weak-coupling box pressure bound or `D(n, α)` along a continuum tuning. |
| `ColinBundschu/mass-gap` (shallow observed `9a93f32`) | No `DSh`, `OneCubeEstimate`, `pressure bound`, or `28684`; only two files match broad numeric terms | **Not usable** | No one-box pressure bound or uniform one-cube estimate. |
| `xiyin137/OSreconstruction` @ `cf0904e`; `mrdouglasny/reflection-positivity` @ `1cf7183` | No `DSh`, one-cube, or pressure-bound hit | **Not usable** | They cover reconstruction and reflection positivity, not the analytic pressure estimate. |

## 3. Sharpest attempt and proof sketch

### 3.1 What Lean already proves (checked, conditional)

1. **Base-box reduction (proven in Lean, no `sorry`).**
   `GapNext.OneBox.onebox_pressure_bound` proves
   `OneBoxOneCubeBound X ψ → StarBoundOK ψ → BaseBoxCertificate X`.
   Anaxia `OneBox.onebox_gap` proves the abstract large-box reduction.
2. **Reduction from a uniform average to `D(n, α)` (proven in Lean).**
   `GapNext.OneCube.oneCubeEstimate_of_joint_resampling` and
   `oneCubeEstimate_iff_exists_uniformAverageStep` prove that a plan with
   fixed `α < 1`, fixed `ℓ > 0`, and class budgets at most
   `α (n_k/2)^4` gives `OneCubeEstimate F`.
3. **Conditional strong-coupling arithmetic (proven in Lean).**
   `strong_coupling_DSh` turns a single-link bound
   `C_{V,j} ≤ (β_W/4) b_j / (1 - 3 β_W)` and a class count
   `∑ b_j ≤ 10 (n/2)^3 - 2 (n/2)^2` into `D(n, alphaStarSU2 β_W n)`.
4. **No gap from `IsWilsonTuning` alone (proven in Lean).**
   `blowupTuning_not_OneCubeEstimate` gives a Wilson tuning with
   `n_k a_k → ∞` and no fixed `α, ℓ`. So scale control is a real hypothesis.
5. **Base arithmetic for Anaxia (proven in Lean in Anaxia).**
   `StarCert.starBound_third` proves the rational bound
   `starBound (1/3) 1012 (575769/500000) ≤ 1/28684`, and
   `StarCert.xstar_lower` proves `1/28684 ≤ log(2/(1 + exp(-1/14341)))`.
6. **Conditional refinement chain (proven in Lean in Anaxia).**
   `RefinementBound.refine_pressure` proves `(R) ⇒ (P)` once `(R)` and the
   base certificate hold. `OrbitBound.orbit_pressure` proves the analogous
   orbit implication. `FractionalSteps.orbit_datum_frac` and
   `TwoDoublings.two_doublings` prove conditional one-cube datum tails.

All of these statements are **conditional reductions or arithmetic**. They
do not prove `OneCubeEstimate` or `(P)`.

### 3.2 Analytic steps: status

| Step | Statement | Status | Evidence |
|---|---|---|---|
| S0 | Fix the physical cube `V_k` with even side `n_k` and `n_k a_k ≤ ℓ`; fix `α < 1`. | **Proven in Lean as definitions**; actual tuning relation is abstract | `TuningFamily`, `OneCubeEstimate` in `OneCube.lean`; `blowupTuning` shows the scale bound is not automatic. |
| S1 | Construct the finite-volume SU(2) Wilson Gibbs specification on `Λ`, its conditional kernels on a cube `V`, and the Dobrushin influence `C_{V,j}`. | **Unproven in Lean; unrefereed in paper** | No file in the local project or audited repos constructs the full SU(2) Gibbs specification and `C_{V,j}` as measure-theoretic objects. |
| S2 | Prove a single-link influence bound for SU(2): `C_{V,j} ≤ g(β_W) b_j` with `g(β_W) = (β_W/4)/(1 - 3β_W)` at strong coupling, and `∑_{j∈c\V} b_j ≤ 10m^3 - 2m^2` with `m = n/2`. | **Partially proven at strong coupling; unproven in general** | Local `strong_coupling_DSh` assumes it. Anaxia `StrongCoupling/Thresholds.lean` proves a Dobrushin row bound for `β_W < 2/9`; `CubeOpen.lean` proves only the perturbation arithmetic. |
| S3 | Extend the single-link influence bound to the weak-coupling regime `β_W → ∞` of the continuum tuning, uniformly in `k`. | **Unproven; one-link finite-state estimate checked, not uniform** | The strong-coupling denominator `1 - 3β_W` vanishes at `β_W = 1/3`. No audited repo has a weak-coupling single-link bound. The checked one-link estimate of [uniform-average-step.md](uniform-average-step.md) grows as `tanh(12 β_W) ~ 12 β_W` and is not uniform. |
| S4 | Average the boundary influence over a joint transverse-link coupling inside the cube and prove, for every class `c`, `∑_{j∈c\V_k} C_{V_k,j} ≤ α (n_k/2)^4` with one fixed `α < 1`. | **Unproven; formal target and one-link estimate checked** | [uniform-average-step.md](uniform-average-step.md) states `OneLinkAveragedDobrushin` (equivalent to `UniformAverageStep` in Lean) and proves a finite-state one-link TV estimate, but the cube comparison T5 and uniform class sum T6 are unproven, so it does not compose with the checked estimate. The massless Gaussian forest-gauge toy violates `D(2, α)` for every `α < 1` (`ForestGauge.lean`). The paper says gauge-fixed disorder at a fixed physical scale is needed; no proof is in the repos. |
| S5 | Obtain `OneCubeEstimate F` from S0--S4. | **Proven conditional in Lean** | `oneCubeEstimate_of_uniform_bounds` and `oneCubeEstimate_of_joint_resampling`; no `sorry`. |
| S6 | Alternative Anaxia route: prove `(R)` or `(A)` on every rung down to the base box `b ≤ 1/3`. | **Proven only on certified rows; unproven in general** | `RefinementBound.refine_pressure`, `OrbitBound.orbit_pressure`, `BaseBox.lean`; certified up to `β_W = 0.3626` with longer base boxes. The `D^rest` polymer family is not bounded beyond `β = 0.3626` (README line 206). |
| S7 | Alternative Anaxia route: deduce `(P)` at the continuum tuning and uniform gap. | **Conditional reduction proven; analytic input open** | `YangMills/OneBox.lean`, `RefinementBound.lean`, `Refinement.lean`; no Lean proof of `(P)`. |

### 3.3 Exact first failing step

The first substantive step that fails is **S3--S4**: the weak-coupling,
uniform averaged single-link influence bound for the actual SU(2) Wilson Gibbs
specification. The finite-scale algebra and the strong-coupling contraction
work. The step that does not work is the extension to `β_W → ∞` and the
uniform class-average bound with one fixed `α < 1`.

For the Anaxia route, the parallel first failing step is the first-strip
`D^rest` polymer bound beyond `β = 0.3626`. A bound
`D^rest ≤ 2.4026·10^{-3}` per link for `1/3 < β ≤ 0.39` would close more of
the first strip, but it is not proved, and the remaining weak-coupling range
also needs control.

### 3.4 Smallest unblocking sub-lemma

The smallest sub-lemma is the **one-link averaged Dobrushin bound**:

> Let `F` be the SU(2) Wilson tuning with `β_k = β_W,k/4`, `a_k → 0`,
> `β_W,k → ∞`, and fixed physical cube `n_k a_k ≤ ℓ`. For each scale `k`, each
> cube `V_k`, and each boundary link `j ∉ V_k`, let `μ^{(0)}_{k,j}` and
> `μ^{(1)}_{k,j}` be the conditional laws on `V_k` given boundary
> configurations that differ only at link `j`. Then there are one fixed
> `α < 1` and nonnegative weights `B_{k,j}`, independent of the boundary
> configuration, such that
>
> ```text
> C_{V_k,j} ≤ B_{k,j}
> and
> ∀ c : Fin 64,  ∑_{j ∈ c \ V_k} B_{k,j} ≤ α (n_k/2)^4.
> ```
>
> Equivalently, there is a joint coupling of `μ^{(0)}_{k,j}` and
> `μ^{(1)}_{k,j}` whose averaged boundary response has this class-sum bound.

This is exactly the bridge from the actual Gibbs measure to `UniformAverageStep`
with the canonical plan `budget k j = B_{k,j}`. Once it is proved,
`oneCubeEstimate_iff_exists_uniformAverageStep` gives `OneCubeEstimate F` with
no new arithmetic. The sub-lemma is still an analytic estimate about the SU(2)
Wilson measure; it is not proved in this project.

**Status update 2026-12-31.** Exact statement, Lean formal target
(`OneLinkAveragedDobrushin`), and a checked finite-state one-link TV estimate
are in [uniform-average-step.md](uniform-average-step.md) and
`lean/GapNext/UniformAverage.lean`. The analytic bound remains **unproven**.
The checked single-link estimate grows like `12 β_W`, and a single-link kernel
does not control the cube comparison (T5); see
[uniform-average-step.md](uniform-average-step.md) §4.

## 4. What is checked and what is not

- **Checked:** local Lean files compile with 0 `sorry` in earlier runs; Anaxia
  `fe2b9ee` builds with 0 `sorry` and 0 `axiom` declarations in run
  `52909898838`; arithmetic certificates `starBound_third`, `xstar_lower` and
  the conditional reductions are in the source.
- **Not checked / not proved:** the SU(2) Wilson Gibbs specification and the
  uniform `C_{V,j}` bound; the weak-coupling extension of `D(n, α)`; `(P)`
  uniformly in the lattice spacing; the equivalence `(P) ↔ OneCubeEstimate` in
  Lean.
- **Strict OSreconstruction comparator:** remains blocked as recorded in
  `report/lean-audit.md`; this work does not revisit the runner.
- **Overall:** `(P)` and `OneCubeEstimate` are **not proved**. The first
  failing step is S3--S4. The next sub-lemma is the one-link averaged
  Dobrushin bound above. On the Anaxia route, the next concrete sub-lemma is
  the first-strip `D^rest` bound (e.g. `≤ 2.4026·10^{-3}` per link on
  `1/3 < β ≤ 0.39`).
