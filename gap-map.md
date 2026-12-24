# Gap map: what the proof needs, and what covers it

The Clay problem (Jaffe–Witten) asks for one thing with two halves:
construct a non-trivial 4D quantum Yang–Mills theory on R^4 for every compact
simple G with Wightman or OS axioms, and prove that its Hamiltonian has a gap
Δ > 0 above the vacuum. The table breaks the proof into pieces. Source IDs
refer to sections in [sources.md](sources.md).

| # | Proof piece | What is required | Sources that cover it | Status |
|---|---|---|---|---|
| 1 | Lattice model and Gibbs measures | Wilson action, gauge invariance, Haar measure, transfer matrix, thermodynamic limit | C1–C5, H (lgt, LatticeGauge), G (2D constructions) | Defined and well studied. Thermodynamic limit at all couplings is standard; continuum limit is not. |
| 2 | Axioms and reconstruction | Reflection positivity, OS axioms, reconstruction of Hilbert space, Hamiltonian and Poincaré action | B1–B4, H (OSreconstruction, OSforGFF, reflection-positivity, lgt) | Tools exist and are partly formalized. Not yet proved for a 4D YM continuum limit. |
| 3 | Strong-coupling mass gap and clustering | Dobrushin uniqueness, cluster expansion, exponential decay of correlations at small β | F1–F3, H (lgt, LatticeGauge, Shariq81), E5 | Proved at strong coupling, in finite and infinite volume. This is far from the continuum regime. |
| 4 | Ultraviolet / continuum limit at weak coupling | Renormalization, asymptotic freedom, control of RG flow to the continuum, reflection positivity after renormalization | D1–D5 (Balaban), E1–E4 (stochastic quantization), C5, J (claims), Nature review | Main open gap. Balaban's 4D program is partial. Stochastic quantization gives local 3D solutions. No complete 4D construction. |
| 5 | Volume-uniform mass gap | A positive gap that survives both the infinite-volume limit and the continuum limit | H (lgt proves strong-coupling gap uniform in volume), J (conditional claims) | Open at weak coupling. Strong-coupling gap does not control β → ∞. |
| 6 | 3D and 2D gauge dynamics | Construct renormalised dynamics, gauge covariance, invariant measures | E1–E4, G (2D YM, abelian Higgs), B5 | 2D YM constructed rigorously. 3D YM–Higgs has local stochastic solutions. 3D pure YM and 4D remain open. |
| 7 | Lower-dimensional and abelian mass generation | Higgs mechanism, mass gap in abelian Higgs models | G (Brydges–Fröhlich–Seiler, abelian Higgs 2019, scalar QED 2026), E6 | Mass generation is rigorous in 2D abelian Higgs and weak-coupling lattice abelian Higgs. The Higgs field is absent in pure YM. |
| 8 | Formal verification | Machine-checked definitions, theorems, and audit of axioms | H (mathlib4 and repos above) | Partial results are machine-checked. Full-proof repos in J are unrefereed and have not passed review. |
| 9 | Numerical evidence | Glueball masses, string tension, Wilson loop area law on the lattice | I (Grid, QUDA, Chroma, MILC, ILDG/JLDG data), C1–C5 | Simulations strongly support confinement and a mass gap. This is evidence, not proof. |
| 10 | Stress tensor, local fields, short-distance matching | Gauge-invariant local fields from F and covariant derivatives; asymptotic freedom and OPE at short distances | B4, Nature review, H | Not achieved for a constructed 4D continuum theory. |

## The missing link

The proof needs uniform control of the 4D continuum limit at weak coupling.
That control must keep reflection positivity and the OS axioms, produce local
gauge-invariant fields, and give a spectral gap that is uniform in volume.
Strong-coupling cluster expansions stop at small β. Stochastic quantization
works locally in 2D and 3D. Two-dimensional Yang–Mills is exactly solvable but
has no propagating gluons. Abelian Higgs models obtain mass from a Higgs field
that pure Yang–Mills does not have. Balaban's renormalization group program is
the closest rigorous route to the weak-coupling 4D limit, and it is incomplete.

## Suggested next checks

1. Rebuild the Lean repos with zero-sorry claims (`lgt`, `OSreconstruction`,
   `reflection-positivity`) and audit `#print axioms` on their headline theorems.
2. Read the claimed full proofs in section J and list the first step that is not
   machine-checked or is conditional.
3. Try small pure-gauge SU(2) lattice runs with Grid or Qlattice to reproduce
   the strong-coupling string tension and the Wilson-loop area law.
