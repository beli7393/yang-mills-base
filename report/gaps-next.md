# Gaps and next lemmas

Status date: 2026-12-25. **No proof of the Clay problem is complete.** These
three pieces are the strongest audited candidates. They are ordered by how much
of the full 4D Yang–Mills proof each one unlocks. "Claim status" follows the
audit legend in [lean-audit.md](lean-audit.md): checked, unchecked, unrefereed.

## 1. Anaxia 4Y-M: one-box reduction and the conditional one-cube gap

**Exact theorem (Lean, checked statically; build not run through this audit's workflow).**
`YangMills.OneBox.onebox_gap` in `YangMills/OneBox.lean` (lines 59–67):

```lean
theorem onebox_gap (X : ℕ → ℝ → ℝ) (hcont : ContinuousOn (X 0) (Set.Ici 0))
    (x βtop : ℝ) (hC : ∀ b, 0 ≤ b → b ≤ βtop → X 0 b ≤ x) (n : ℕ) (β : ℝ)
    (hne : ({b | 0 ≤ b ∧ X n β ≤ X 0 b} : Set ℝ).Nonempty)
    (hE : sInf {b | 0 ≤ b ∧ X n β ≤ X 0 b} ≤ βtop) (t : ℝ)
    (hlow : Real.log (1 + Real.exp (-t)) ≤ X n β) :
    Real.log (1 / (Real.exp x - 1)) ≤ t
```

The paper claim (README, "What the paper proves") is conditional: for 4D
SU(2) Yang–Mills in every Wightman continuum limit along the asymptotic-freedom
tuning, the mass gap is `Δ = t₀⁻¹ log(63/32)`, **given** one pressure bound
`(P)` on a fixed-size box, uniform in the lattice spacing. The Lean file proves
the abstract reduction, not `(P)` and not the existence of the continuum limit.
Repository: <https://github.com/anaxia-research/4Y-M>, commit `3f9d60d`
(2026-12-24). Actions scan in run
[51708564534](https://github.com/beli7393/yang-mills-base/actions/runs/51708564534):
107 Lean files, 23,490 lines, 0 `sorry`, 0 `admit`, 0 `axiom` declarations;
`axioms.txt` reports 3,076 theorems using only `propext`, `Classical.choice`,
`Quot.sound`. Claim status: **build checked** in GitHub Actions run
`51708564534` (`lake build` exit 0 in 606.9 s); **unrefereed** (preprint, no
peer review).

**Gaps.**
- Bound `(P)` is a hypothesis. It is not proved.
- The exact-arithmetic box certificate covers only `0 ≤ b ≤ 1/3` on the
  `2024³ × 1012` lattice. Certified tails stop near `β = 0.3626`; README line
  153 says `D^rest` is not bounded, so the first strip beyond `β = 0.3626`
  remains to be established.
- The paper's Theorem 13.15/Corollary 13.17 is a paper theorem, not a Lean
  theorem in this repository. No Lean declaration constructs a 4D Wightman
  theory or proves the Clay statement.

**First crisp missing lemma.** Prove the one-box pressure bound, e.g.
`X(1012; b) ≤ x*` for all `b` on the tuning range, uniformly in the lattice
spacing; equivalently prove the one-cube Dobrushin–Shlosman estimate under the
continuum tuning. This single estimate unlocks the conditional mass-gap theorem
for every Wightman continuum limit (gap-map pieces 4 and 5).

**Started in this project (2026-12-25).** File
[`lean/GapNext/OneBox.lean`](../lean/GapNext/OneBox.lean), one lemma:

```lean
theorem onebox_pressure_bound
    (X : PressureFamily) (ψ : ℝ → ℝ)
    (hcube : OneCubeEstimate X ψ) (hstar : StarBoundOK ψ) :
    BaseBoxCertificate X
```

Here `PressureFamily := ℕ → ℝ → ℝ`, `betaTop = 1/3`, `xStar = 1/28684`,
`BaseBoxCertificate X` is `∀ b, 0 ≤ b → b ≤ betaTop → X 0 b ≤ xStar`,
`OneCubeEstimate X ψ` is `∀ b, 0 ≤ b → b ≤ betaTop → X 0 b ≤ ψ b`, and
`StarBoundOK ψ` is `∀ b, 0 ≤ b → b ≤ betaTop → ψ b ≤ xStar`. The proof is the
transitivity step `(hcube b hb0 hb).trans (hstar b hb0 hb)`.

- **Build:** success in GitHub Actions run
  [51709652902](https://github.com/beli7393/yang-mills-base/actions/runs/51709652902)
  on remote commit `f20cf2d0f1286e90dbeb2230a5c12969f660a754` (target
  `beli7393/yang-mills-base@f20cf2d…#lean`): `lake build` exit 0 in 11.6 s
  (8,477 jobs, cache hit), artifact `lean-audit-merged-51709652902`. Scan:
  **2 Lean files, 0 `sorry`, 0 `admit`, 0 `axiom` declarations**. The first
  attempt (run `51708564583`) failed because `betaTop` and `xStar` needed
  `noncomputable`; that error is fixed and the green run is the later one.
- **What closed:** the exact conditional reduction from the one-cube estimate
  and the numeric star bound to the base-box certificate. Only that reduction
  is machine-checked; the theorem assumes both hypotheses.
- **What remains:** `OneCubeEstimate X ψ` is not proved for the actual 4D
  SU(2) lattice pressure, and no specific `ψ` or analytic estimate is
  constructed. `StarBoundOK ψ` is also a hypothesis here; the numeric
  `1/28684` inequality lives in Anaxia's `StarCert.lean`, not in this file.
- **Next missing step:** take Anaxia's `starBound_third` / `certificate_third`
  (or restate its star bound) as a concrete `ψ` with `StarBoundOK ψ`, then
  attack the actual analytic input `OneCubeEstimate` (the one-cube
  Dobrushin–Shlosman estimate uniform along the continuum tuning).

## 2. OSreconstruction: Euclidean-to-Wightman reconstruction

**Exact theorem (Lean, checked statically; GitHub Actions build success,
runs `51702445165` and `51700252265`).**
`os_to_wightman` in
`os-reconstruction/OSReconstruction/Wightman/Reconstruction/Main.lean`
(lines 30–34):

```lean
theorem os_to_wightman (OS : OsterwalderSchraderAxioms d)
    (linear_growth : OSLinearGrowthCondition d OS) :
    ∃ (Wfn : WightmanFunctions d),
      IsWickRotationPair OS.schwinger Wfn.W
```

The package also states `wightman_to_os`, `os_to_wightman_osii_original`, and
`wightman_to_os_axioms`; three comparator targets are
`OSReconstruction.e_to_r_specification`, `e_to_r_osii_specification`, and
`r_to_e_specification`. Repository:
<https://github.com/xiyin137/OSreconstruction>, commit `cf0904e` (2026-11-02).
Static scan: 855 Lean files, 349,419 lines; the only 3 `sorry` tokens are in
`os-reconstruction/verification/comparator/Challenge.lean`, the comparator's
intentional placeholder file, excluded from `defaultTargets`. No project axiom
declarations. Claim status: **checked statically and build checked** in GitHub
Actions (`lake build` exit 0; see [lean-audit.md](lean-audit.md)). Comparator
in run `51708564534`: **strict mode failed with exit 1** at the landrun sandbox
(Landlock ABI v8 on the runner, v9 required); **development mode** (explicitly
unsandboxed, `--development`) built `Solution`, exported `e_to_r`, `e_to_r_osii`,
`r_to_e`, and the Lean default kernel accepted the solution (`Your solution is
okay!`); combined post command exit 0 in 575.9 s. Strict sandboxed comparator:
**unchecked**; development comparator: **checked** in Actions; **unrefereed**.

**Gaps.**
- The forward theorem assumes `OsterwalderSchraderAxioms d` and an
  arity-dependent `OSLinearGrowthCondition`. The package does not inhabit
  either one, and it explicitly constructs no Yang–Mills theory.
- The reverse theorem does not assert E0-prime growth; operator/GNS
  reconstruction is outside the package.
- A 4D Yang–Mills Euclidean measure satisfying these axioms is not provided.

**First crisp missing lemma.** Construct a weak limit of 4D SU(2) Wilson-lattice
Schwinger functions that satisfies OS1–OS4 (in particular OS3 reflection
positivity and Euclidean covariance) and the arity-linear growth condition.
Unlocks gap-map piece 2: it turns any Euclidean 4D Yang–Mills construction
into the Wightman theory required by the Clay statement.

## 3. lgt: strong-coupling lattice mass gap

**Exact theorem (Lean, checked statically; GitHub Actions build success,
run `51700252265`).**
`ym_mass_gap_rate_exists` in `LGT/MassGap/StrongCoupling.lean` (line 2180),
with `ym_mass_gap_exponential_decay` at line 2049:

```lean
theorem ym_mass_gap_rate_exists
    (n : ℕ) (hn : 1 ≤ n) (d N : ℕ) (hd : 2 ≤ d) (hN : 2 < N) [NeZero N]
    [CompactSpace (unitaryGroup (Fin n) ℂ)]
    [SecondCountableTopology (unitaryGroup (Fin n) ℂ)]
    [HasHaarProbability (unitaryGroup (Fin n) ℂ)]
    [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]
    (β : ℝ) (hβ_pos : 0 < β)
    (hβ_small : β < 1 / (4 * ↑n * ↑(maxNeighbors d))) :
    ∃ (m : ℝ), 0 < m ∧ ∀ (plaq : Finset (LatticePlaquette d N))
        (p q : LatticePlaquette d N),
      |connected2pt ... p q| ≤
        32 * (↑n : ℝ) ^ 2 / (dobrushinAlpha n d β * (1 - dobrushinAlpha n d β)) *
          Real.exp (-m * latticePlaquetteDist d N p q)
```

Repository: <https://github.com/mrdouglasny/lgt>, commit `b8793cc`
(2026-07-21). Static scan: 31 Lean files, 10,060 lines, 0 `sorry`, 0 `admit`,
0 `axiom` declarations. Its own `formalization.yaml` limits the result to the
strong-coupling window and notes that the 2D Doeblin path and some RG
scale-transfer fields remain hypotheses. Claim status: **checked statically and
build checked** in GitHub Actions (`lake build` exit 0; see
[lean-audit.md](lean-audit.md)); **unrefereed**.

**Gaps.**
- Strong coupling only: `β < 1/(4 n maxNeighbors d)`. It does not reach the
  weak-coupling continuum regime.
- Fixed finite torus `(Z/N)^d`, `N ≥ 3`, `U(n)` (other compact groups need a
  `HasGaugeTrace` instance). No continuum limit, no local fields, no
  Poincaré action.
- No volume-uniform weak-coupling gap.

**First crisp missing lemma.** Prove a spectral gap for the 4D SU(2) Wilson
transfer matrix that is uniform in the spatial volume at weak coupling:
`∃ Δ₀ > 0, ∀ L, β, λ₁(T_L | Ω⊥) ≤ exp(-Δ₀)` in the weak-coupling window.
Unlocks gap-map pieces 3–5 from the lattice side: it moves the proved
strong-coupling mass gap toward the continuum regime that Anaxia's one-box
reduction and OSreconstruction consume.
