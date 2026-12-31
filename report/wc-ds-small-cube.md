# WC-DS test on the smallest non-trivial T5 cube

Date: 2026-12-31. Status: **bound calculation only; no proof claim**. This note
tests whether the one-link estimate `tanh(12 β_W)` supplies the WC-DS
hypotheses of [t5-reassess.md](t5-reassess.md) on the smallest cube that
matters for T5. Script:
[`tools/wcds_small_cube.py`](../tools/wcds_small_cube.py). Raw output:
[`report/wc-ds-small-cube-output.txt`](wc-ds-small-cube-output.txt).

## 1. Smallest cube for T5

Name: **`V_2`**, the open side-2 cube `V_2 = {0,1}^4` in `ℤ^4`.

- Side length: `n = 2` lattice spacings. `n = 2` is the smallest even side
  allowed by `TuningFamily` and T5 (`n_k ≥ 2`, `Even n_k`); it gives
  `N_2 = (2/2)^4 = 1`.
- Sites: `2^4 = 16`.
- Interior links: `32` (one forward link in each of 4 directions from the
  half of the sites with coordinate `0` in that direction).
- Class structure: a link class is `(x mod 2ℤ^4, μ)` with `x ∈ ℤ^4` and
  `μ ∈ {1,2,3,4}`; there are `4 · 2^4 = 64` classes, matching `Fin 64`.
  `V_2` uses `32` of the 64 link classes, one interior link per used class.
- Boundary links touching a `V_2` plaquette: `160` distinct links, spread over
  all `64` classes. The largest number in one class is `3`.
- Interior-boundary incidence pairs `(e,j)` (interior link `e`, outside link
  `j`, sharing a plaquette): `288`; the largest count in one class is `6`.
- Interior link graph: every interior link lies in `3` interior plaquettes and
  has `9` interior neighbours sharing a plaquette. The matrix `R = t A` is
  `9`-regular, with `t = tanh(12 β_W)`, so its largest row sum and spectral
  radius are both `r = 9t`.

## 2. Bound used

This is the available one-link bound, not the exact `SU(2)` cube kernel:

```text
t(β_W) = tanh(12 β_W),
R_{e,e'} = t if e,e' ∈ V_2 share a plaquette, else 0,
B_{e,j} = t if e ∈ V_2 and j ∉ V_2 share a plaquette, else 0.
```

The interior contraction ratio is `r = λ_max(R) = 9 t(β_W)`. The unweighted
row sum for `w ≡ 1` is also `9 t`; no weight can make the row-sum bound less
than the spectral radius `9 t`.

The direct class cap is
`K_c = ∑_{j∈c\V_2} ∑_{e∈V_2} B_{e,j} = p_c t`, where `p_c` is the number of
incidence pairs in class `c`; `max_c p_c = 6`, so `max_c K_c = 6 t`.
WC-DS would need `K_c / N_2 ≤ α < 1` and `r < 1`, because its boundary cap is
`(1/(1-r)) K_c`.

## 3. Numbers at weak couplings

`V_2`, `N_2 = 1`, `p_max = 6`, `r = 9 tanh(12 β_W)`.

| `β_W` | `t = tanh(12 β_W)` | `r = 9t` | margin `1 - r` | direct class cap `6t` | `cap / N_2` | WC-DS cap with `1/(1-r)` |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 1.000000 | 9.000000 | -8.000000 | 6.000000 | 6.000000 | invalid (`r > 1`) |
| 4 | 1.000000 | 9.000000 | -8.000000 | 6.000000 | 6.000000 | invalid (`r > 1`) |
| 8 | 1.000000 | 9.000000 | -8.000000 | 6.000000 | 6.000000 | invalid (`r > 1`) |
| 16 | 1.000000 | 9.000000 | -8.000000 | 6.000000 | 6.000000 | invalid (`r > 1`) |

At `β_W = 2`, `t = tanh(24) = 1 - 2.8·10^{-21}`; the table rounds to six
decimals. For `β_W ≥ 4` the difference from 1 is below `10^{-40}`. As `β_W`
grows, `r` increases from `9 - 2.6·10^{-20}` toward `9`; the margin
`1 - r` decreases slightly toward `-8`. It never becomes positive.

## 4. Reading of the numbers

- **Interior contraction:** `r ≈ 9 > 1` at every tested coupling; the margin
  is `1 - r ≈ -8`. There is no `r < 1` with positive margin.
- **Boundary class cap:** even before applying `1/(1-r)`, the direct class cap
  is `6 t ≈ 6 > 1 = N_2`, so `α` would have to be at least `6`, not `< 1`.
  The WC-DS factor `1/(1-r)` is undefined because `r ≥ 1`.
- **Trend:** the margin does not stay positive and does not shrink toward
  zero from below; it stays near `-8` and becomes slightly worse as `β_W`
  grows. The one-link bound cannot support WC-DS at any of `β_W = 2,4,8,16`.

## 5. What this means for T5 and the pressure bound

These numbers **kill the one-link route to WC-DS on `V_2`**. They do **not**
prove that the true `SU(2)` cube kernels have `r ≥ 1`; the entries `R_{e,e'}`
and `B_{e,j}` above are upper bounds, and the true cube conditional law may
have cancellations. But with the only proved/stated one-link input
`tanh(12 β_W)`, WC-DS fails already on the smallest cube at every weak
coupling tested: the interior contraction is off by a factor of about `9`, and
the class cap by a factor of at least `6`.

Therefore:

- **T5** is not supported by these numbers. It stays unproved and cannot be
  closed by summing the current one-link estimates.
- **Pressure bound `(P)` / `OneCubeEstimate`** stays open. The S4 gate is not
  reached by this route. A future proof must supply a genuinely different
  cube input, such as block-averaged variables or the joint transverse-link
  coupling of the paper, and must beat both the factor `9` and the class cap
  `6` with constants uniform as `β_W → ∞`.

Verdict: `r = 9.000000`, `1 - r = -8.000000`, and direct class cap
`6.000000` at `β_W = 2,4,8,16`; the one-link-bound WC-DS is not live.
