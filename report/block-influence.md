# Block influence and the road past strong coupling

Date: 2026-12-25. Source: OpenAI follow-up in `arm-notes.md` (block Dobrushin
route). Lean files:
[`lean/GapNext/BlockInfluence.lean`](../lean/GapNext/BlockInfluence.lean) and
[`lean/GapNext/SU2BlockSystem.lean`](../lean/GapNext/SU2BlockSystem.lean).

## What is defined

- `BlockInfluence B`: a conditional law of block `y` when block `x`'s boundary
  datum is set to `false` or `true`; `law_nonneg` and `law_sum_one` make each
  law a probability law.
- `BlockInfluence.d x y`: the total-variation change in the conditional law of
  block `y` when block `x`'s boundary datum changes. For `x = y`, `d x x = 0`
  by convention.
- `SU2BlockDatum n D`: block-lifting data for a cube datum `D`. It has block
  count `B = N_n = (n/2)^4` (block scale `R = 2`), a map `blockOf` from links
  to blocks, one cube block, and the condition that each class has at most one
  link in each block. The cube-block coefficient is at most `1`; a link in
  another block is bounded by that block's off-diagonal row sum.
- `SU2BlockSystem F`: block-lifting data at every scale of a tuning.
- `SU2BlockContraction F S alpha`: the named contraction hypothesis,
  `0 <= alpha`, `alpha < 1`, and for every scale `k` and every block `y`,
  `sum_{x != y} d_k(x,y) <= alpha`.

## Bridge lemma and constants

`su2_DSh_of_block_contraction` proves the single-scale bridge:

> If the row sums of `d` are at most `alpha`, then every class sum is at most
> `blockAlpha B alpha * N_n`, where
> `blockAlpha B alpha = (1 + (B - 1) alpha) / B`.

The proof splits each class into the cube block and the other blocks. The cube
block has at most one link of the class, with coefficient at most `1`. Each of
the other `B - 1` links is bounded by the block row sum `alpha`. Thus the class
sum is at most `1 + (B - 1) alpha`. Since `N_n = B`, this gives the constant
`blockAlpha B alpha`. For `B >= 2` and `alpha < 1`, Lean proves
`blockAlpha B alpha < 1`.

For a tuning, `oneCubeEstimate_of_block_contraction` uses the uniform constant
`(1 + alpha) / 2 < 1`. It proves `OneCubeEstimate F` from
`SU2BlockContraction F S alpha`, a scale bound `n_k a_k <= l` with `l > 0`,
and the block data. `su2_DSh_of_block_contraction_uniform` states the same
single-scale bound at `(1 + alpha) / 2`.

## Real block system at strong coupling

`lean/GapNext/SU2BlockSystem.lean` constructs the real block system for the
finite-volume `Q8` SU(2) Wilson measure. For torus side `n = 2 * M + 2`
(`N = 2 * M + 1`), it defines block scale `R = 2`, block count
`B = (M + 1)^4 = N_n`, the block of each link, block states, the full block
conditional kernel `blockKernel`, and proves `blockPartition_pos`,
`blockKernel_nonneg`, and `blockKernel_sum_one`. A distinguished link in each
block gives a Boolean boundary datum and a Boolean block observable. The
induced `realBlockInfluence` is a `BlockInfluence B`, and `d_k(x,y)` of
`BlockInfluence.lean` applies to it.

The strong-coupling row-sum bound uses the same region `SU2SmallBeta (2 * M + 1) β`
with no smaller region. Changing one boundary link changes `plaquetteSum` by
at most `boundaryD = 32`. The weight ratio is at most `1 + 64 β`; the ratio of
two block conditional laws is at most `(1 + 64 β)^2`; so the total-variation
change is at most `(1 + 64 β)^2 - 1 ≤ 192 β`. The row sum over all other
blocks is at most `B * 192 β ≤ 3 / 16 < 1 / 4`. Thus
`su2_real_block_contraction_strong` proves `SU2BlockContractionAt` with
`alpha = 1 / 4`. The real datum `su2BlockCubeData` with `realBlockDatum`
(`M >= 1`) and the bridge give `DSh` with uniform constant
`(1 + 1 / 4) / 2 = 5 / 8` (`su2_real_block_DSh_strong`).

The tuning-level `SU2BlockContraction F S alpha` quantifies over all scales of
a `TuningFamily`, whose coupling tends to infinity. It is not proved at strong
coupling, and we do not claim it.

## Beta outside the strong-coupling region

We tested the monotone-decrease idea on the `Q8` datum numerically (a Python
reproduction of `condFlipMean` at `trivialConfig` for torus `N = 2`, side 3).
The values of `su2Influence` are `0` at `β = 0`, `1.80 * 10^-5` at `β = 0.001`,
`1.80 * 10^-3` at `β = 0.01`, `0.0443` at `β = 0.05`, `0.1685` at `β = 0.1`,
and `0.9805` at `β = 0.5`. The influence increases with `β` in this test, so
monotone decrease is false. This is a numeric counterexample to the direction,
not a proof that the block contraction fails. No proof is given outside the
strong-coupling region.

## End position

At strong coupling, for every `M >= 1` and every `β` with
`SU2SmallBeta (2 * M + 1) β`, the real block system is built and its row sums
are at most `1 / 4`, so the bridge gives `DSh` with constant `5 / 8`. The
tuning-level `SU2BlockContraction` across all scales, and any contraction at
crossover or weak coupling, remain open research. The small-`β` restriction in
`SU2Boundary.lean` stays in place, and the honest chance for the full SU(2)
bound by this route is still about 10 percent.

## What this does and does not prove

- **Proved:** the total-variation definition of `d_k`, the named
  `SU2BlockContraction` hypothesis, the bridge from a uniform block row-sum
  bound to `DSh` and `OneCubeEstimate`, and the constants
  `blockAlpha B alpha` and `(1 + alpha) / 2`. The real block partition and
  conditional kernel, the induced `BlockInfluence`, and the one-scale
  strong-coupling row bound `1 / 4` and `DSh` constant `5 / 8` are proved.
- **Not proved:** the tuning-level `SU2BlockContraction` for the actual SU(2)
  Wilson measure. The uniform contraction bound at crossover and weak
  coupling is open research today.
- **Small `beta`:** the restriction in `SU2Boundary.lean` is left in place. It
  is not removed this turn.
- **No Clay claim.** This is a conditional bridge plus one strong-coupling
  estimate, not a proof of the uniform bound for SU(2).

## Honest chance

The bridge, the finite combinatorics, and the strong-coupling block kernel are
now formalized. The hard analytic input is a volume-uniform block contraction
with a strict margin below `1` through the crossover and weak-coupling regime,
while controlling gauge zero modes and topological sectors. My honest chance
that this route closes the full SU(2) bound with current technology in the next
five to ten years is low, about 10 percent. The deterministic step and the
strong-coupling start are ready; the nonperturbative uniform estimate is the
open part.

## Check of the N = 2 failure in `SU2Boundary.lean`

The failure at `N = 2` is not repaired by a different class split:

- The target is `10 * (3/2)^3 - 2 * (3/2)^2 = 117/4 = 29.25`.
- Each boundary-link pair has weight `2 * boundaryD = 64`, and `64 > 117/4`.
- Any nonempty class therefore has class sum at least `64`, above the target.
  Splitting the class set cannot reduce the weight of a single link below
  `64`; merging classes only increases it.
- A larger `Q8`-like subgroup would add link values, but `CubeData` allows
  only `Fin 64` classes, and the one-link change bound stays `2` per plaquette,
  so `boundaryD = 32` and the weight `64` do not decrease.

The exact failure is already recorded by `su2_boundary_orbit_target_at_two`,
`su2_boundary_orbit_shortfall_at_two`, and
`su2_boundary_orbit_fails_at_two` (shortfall `139/4`). We leave the `N = 2`
case as a recorded obstruction and keep the condition `SU2BoundaryLarge N`
(`N >= 3`).

## Build

GitHub Actions run
[51748905301](https://github.com/beli7393/yang-mills-base/actions/runs/51748905301)
on commit `b23ae4b88cbadbdfa79b400839fddc46b7a66da6`: `build_result=success`,
`lake build` exit 0 in 44.6 s, **10 Lean files, 3138 lines, `sorry=0`,
`admit=0`, `axiom decl=0`**. It adds the real block system file
`SU2BlockSystem.lean`. The first run `51748118940` failed on proof-script
details; commit `b23ae4b` fixed them.

Earlier block-influence run
[51745513882](https://github.com/beli7393/yang-mills-base/actions/runs/51745513882)
on commit `b52a00d2ad73796f068c7075c117e03e410e599b`: `build_result=success`,
`lake build` exit 0 in 35.8 s, **9 Lean files, 2425 lines, `sorry=0`,
`admit=0`, `axiom decl=0`**. The first block-influence run `51744801049` failed
on two proof-script details; commit `b52a00d` fixed them.
