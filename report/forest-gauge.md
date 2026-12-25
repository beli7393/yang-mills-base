# Forest/axial gauge failure test (Route A)

Date: 2026-12-25. Source: hexagon:2610.00341v3, Remark 63 p. 34, Proposition 64
pp. 34–35, and the forest-gauge discussion p. 40. **This is a small-lattice
check of the quadratic forest-gauge model, not a proof about the full SU(2)
Wilson theory.**

## Small lattice

Take `d = 1`, `n = 2`, so `V = {0, 1}` and `N_n = (n/2)^d = 1`. The Dirichlet
Laplacian of the quadratic forest-gauge field (Proposition 64) is

```text
L_2 = [[ 2, -1],
       [-1,  2]].
```

For mass term `t >= 0`, `G = (t + L_2)^{-1}`. The boundary coefficient for the
right exterior site is `C_{V,j} = G_{0,1} + G_{1,1}`. For every class,
`K_c = C_{V,j}` because `N_2 = 1` and there is one relevant exterior site.

## Exact check

- At `t = 0` (massless): `G = (1/3)[[2,1],[1,2]]`, so `C_{V,j} = 1/3 + 2/3 = 1`.
  Hence `K_c = 1 = N_2`. The cube bound `D(2, α)` requires `1 <= α * 1`, so it
  **fails for every `α < 1`**.
- At `t = 1`: `G = (1/8)[[3,1],[1,3]]`, so `C_{V,j} = 1/8 + 3/8 = 1/2`.
  Hence `D(2, α)` holds at `α = 1/2`, and fails for `α < 1/2`.

## Lean check

`lean/GapNext/ForestGauge.lean` records the finite obstruction as
`forestToyData : CubeData 2` with one outside link of coefficient `1`, one
class, and `Ntrans 2 = 1`:
`forestToy_fails_DSh : α < 1 -> ¬ DSh forestToyData α`, and
`forestToy_holds_at_one : DSh forestToyData 1`.

## Verdict and obstruction

**Route A verdict: fails in the small-lattice forest-gauge model.** At `t = 0`
the same constant `α < 1` is impossible, for every `n` (paper Prop. 64 p. 35
says `α_n = 1` when `t = 0`). The reason is the zero mode: without a mass term,
the quadratic gauge-fixed field does not decorrelate across the cube boundary.
Adding a mass `t > 0` gives `α_n(t) < 1`, and p. 35 shows a uniform `α < 1`
when `t n^2` is bounded below in physical units.

This does not prove that `(D)` fails for the actual 4D SU(2) Wilson theory.
The paper says the forest-gauge variables may fluctuate on all scales and
that `(D)` may need block-averaged variables (p. 34). The small-lattice check
shows only that the forest-gauge version cannot be taken for granted at the
same constant: the missing ingredient is gauge-fixed disorder at a fixed
physical scale (p. 40), not proved.
