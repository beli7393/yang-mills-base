# SU(2) strong-coupling boundary datum and orbit count

Date: 2026-12-25. Lean file:
[`lean/GapNext/SU2Boundary.lean`](../lean/GapNext/SU2Boundary.lean).

## What is built

`su2BoundaryData N β hN` is a boundary-only cube datum for cube side `N + 1`.

- `Link := Fin 8 × Fin 8`: eight boundary links times eight `Q8` values.
- `classOf := boundaryClass`: injective map `Fin 8 × Fin 8 → Fin 64`, so
  there are **64 classes**, one for each boundary link and `Q8` value.
- `out := Finset.univ`; `cube := ∅`. Interior links are not in the datum;
  they are summed out. No class sum includes an interior link.
- The eight boundary links use direction `0`, with base coordinates
  `(i mod 4, i div 4, 0, 0)` for `i : Fin 8`.
- `hN : SU2BoundaryLarge N`, where `SU2BoundaryLarge N := 3 ≤ N`.

## Explicit constants and orbit count

- Sharp one-link change constant: `boundaryD = 32`. Changing one link touches
  at most 16 ordered plaquette terms, and each character changes by at most 2.
- `abs_plaquetteSum_update_le_32` proves the sharp change bound.
- `boundaryD_le_strongD` and `beta_boundaryD_le` show
  `β * boundaryD ≤ 1/2` in the small-`β` region.
- Orbit weight: `b = 2 * boundaryD = 64`.
- Orbit target: `10 m³ − 2 m²` with `m = (N + 1)/2`.
- `su2_boundary_orbit_count` proves, for every class `c : Fin 64`,
  `∑_{p ∈ out, classOf p = c} 64 ≤ 10 m³ − 2 m²`, for `N ≥ 3`.
- `boundary_orbit_target_ge_64` proves `64 ≤ 10 m³ − 2 m²` for `N ≥ 3`.
  At `N = 3` the target is `72`.

## Exact failure at N = 2

The old one-class datum `su2CubeData` does not satisfy the orbit count; its
full-torus class sum is far larger than the target. That predicate
`SU2OrbitCountBound` is not proved on the old datum (and is false there).

For the new boundary datum, the count fails at `N = 2` (cube side `n = 3`):

- class weight: `64`;
- orbit target: `10 * (3/2)^3 − 2 * (3/2)^2 = 117/4 = 29.25`;
- exact shortfall: `64 − 117/4 = 139/4 = 34.75`.

Lean records this in `su2_boundary_orbit_target_at_two`,
`su2_boundary_orbit_shortfall_at_two`, and
`su2_boundary_orbit_fails_at_two`. The conditional version for the new
datum names the extra condition `SU2BoundaryLarge N` (`N ≥ 3`).

## Restated strong-coupling theorem

`su2_boundary_strong_coupling` is the restatement of
`su2_strong_coupling_conditional` for the boundary datum. It states:

> For `SU2SmallBeta N β` and `SU2BoundaryLarge N`,
> `DSh (su2BoundaryData N β hN) (alphaStarSU2 (4β) (N + 1))`.

It uses no orbit-count hypothesis. The coefficient bound and the orbit count
are both proved in the file.

## Build and status

- GitHub Actions run
  [51742711783](https://github.com/beli7393/yang-mills-base/actions/runs/51742711783)
  on commit `46756288d75beab407c9a1e1fe827799f93ecdba`:
  `build_result=success`, `lake build` exit 0 in 27.9 s,
  **8 Lean files, 2142 lines, `sorry=0`, `admit=0`, `axiom decl=0`**.
- Earlier runs `51739043853`, `51739648963`, `51740316053`, `51741123253`,
  and `51741926512` failed in proof-script details of `SU2Boundary.lean`.
  Commits `eac42be`, `1338197`, `ef2cae3`, `2a0d5a5`, and `4675628` fixed
  the indicator-sum induction and cast arithmetic.
- The present model uses the eight-element `Q8` approximation, not the full
  Haar SU(2) group.

## What is proved, and what remains open

- **Proved at strong coupling:** the explicit small-`β` region
  `SU2SmallBeta N β := 0 ≤ β ∧ β * 32(N+1)^4 ≤ 1/2`; the sharp coefficient
  bound with `boundaryD = 32`; the orbit count for the 64-class boundary
  datum when `N ≥ 3`; and `DSh` for that datum from `SU2SmallBeta` and
  `SU2BoundaryLarge` alone.
- **Open:** a uniform `K_c ≤ α N_n` for all scales `k`; the weak-coupling
  side; and the actual SU(2) Wilson measure beyond the finite `Q8` model.
- **No Clay claim.** This is a finite-volume strong-coupling step.
