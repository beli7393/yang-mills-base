# Yang–Mills Existence and Mass Gap: source list

Compiled 2026-12-24. Links were checked on that date. "Contributes" says what
the source gives us. It does not say the source is correct or peer reviewed;
claimed proofs are marked as such.

## A. Problem statement and status

| Source | Link | Contributes |
|---|---|---|
| Jaffe & Witten, *Quantum Yang–Mills Theory* (Clay official problem description) | https://claymath.org/wp-content/uploads/2022/06/yangmills.pdf | Defines the exact task: for every compact simple gauge group G, construct a non-trivial Yang–Mills theory on R^4 with Wightman or Osterwalder–Schrader axioms, local gauge-invariant fields, correct short-distance physics, and mass gap Δ > 0. |
| Clay Mathematics Institute, *Yang–Mills & the Mass Gap* | https://www.claymath.org/millennium/yang-mills-the-maths-gap | Official problem page. Lists the problem as unsolved. |
| *The Yang–Mills Millennium problem*, Nature Reviews Physics (Jan 2026) | https://www.nature.com/articles/s42254-025-00909-2 | Review of the problem, physical background, and current approaches: stochastic quantization, strong-coupling expansion, need for more computational renormalization group work. |
| A. Jaffe, *Constructive quantum field theory* (2000) | https://ncatlab.org/nlab/files/Jaffe-CQFT.pdf | Short history of constructive QFT; explains why a non-trivial 4D non-linear QFT, and Yang–Mills in particular, is the open case. |
| S. J. Summers, *A Perspective on Constructive Quantum Field Theory* (arXiv:1203.3991) | https://arxiv.org/abs/1203.3991 | Survey of rigorous QFT models and construction methods. States that pure 4D Yang–Mills remains open. |
| *Is the Yang–Mills Millennium Problem solved? Status of OpenAI's Lean proofs* (30 Nov 2026, nLab file) | https://ncatlab.org/nlab/files/YM-Mass-Gap-Status_2026-11-30.pdf | Unofficial status summary. It says the mass gap is not claimed. Use as a pointer, not as a refereed source. |
| *Three-dimensional Abelian and non-Abelian gauge Higgs theories* (arXiv:2410.05823) | https://arxiv.org/abs/2410.05823 | Review of 3D lattice gauge–Higgs models, phases, and mass generation; useful for lower-dimensional comparisons. |

## B. Axioms and constructive QFT

| Source | Link | Contributes |
|---|---|---|
| Osterwalder & Schrader, *Axioms for Euclidean Green's functions* I, Comm. Math. Phys. 31 (1973) | https://doi.org/10.1007/BF01645738 | The OS axioms. Gives necessary and sufficient conditions for Euclidean Green's functions to define a Wightman field theory. |
| Osterwalder & Schrader, *Axioms for Euclidean Green's functions* II, Comm. Math. Phys. 42 (1975) | https://doi.org/10.1007/BF01608978 | Corrected and extended axioms and reconstruction. |
| Glimm & Jaffe, *Quantum Physics: A Functional Integral Point of View* (Springer, 1987) | https://doi.org/10.1007/978-1-4612-4728-9 | Standard constructive QFT text: Gaussian measures, P(φ)₂, φ⁴, cluster expansions, reflection positivity. |
| *Axioms for Quantum Yang–Mills Theories – 1. Euclidean Axioms* (arXiv:2112.08575) | https://arxiv.org/abs/2112.08575 | Proposes Euclidean axioms for gauge theories. Imposes reflection positivity only on gauge-invariant functions. |
| A. N. Sengupta, *Yang–Mills in two dimensions and Chern–Simons in three* | https://www.math.lsu.edu/~sengupta/papers/BonnCS2009June2010.pdf | Short survey of rigorous 2D Yang–Mills and 3D Chern–Simons; explains why 3D Yang–Mills is open. |

## C. Lattice gauge theory foundations

| Source | Link | Contributes |
|---|---|---|
| K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10, 2445 (1974) | https://doi.org/10.1103/PhysRevD.10.2445 | Defines lattice gauge theory and the Wilson action. Keeps exact gauge invariance without gauge fixing. |
| K. Osterwalder & E. Seiler, *Gauge field theories on a lattice*, Ann. Physics 110, 440–471 (1978) | Journal citation only | Rigorous formulation of lattice gauge theories and their Euclidean structure. |
| E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics 159 (Springer, 1982) | Book citation only | Rigorous lattice gauge theory as a constructive QFT problem; strong-coupling results. |
| J. B. Kogut, *An introduction to lattice gauge theory and spin systems*, Rev. Mod. Phys. 51, 659 (1979) | Journal citation only | Classic physics review of lattice gauge theory, phase structure, confinement. |
| S. Chatterjee, *Yang–Mills for probabilists* (arXiv:1803.01950) | https://arxiv.org/abs/1803.01950 | Poses the Euclidean Yang–Mills continuum limit as problems in probability. Review of rigorous literature. |

## D. Renormalization group and Balaban's program

| Source | Link | Contributes |
|---|---|---|
| T. Balaban, *Propagators and renormalization transformations for lattice gauge theories I*, Comm. Math. Phys. 95 (1984) | https://doi.org/10.1007/BF01215753 | Propagators and RG transformations for lattice gauge fields. First part of the four-dimensional RG program. |
| T. Balaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys. 99 (1985) | https://doi.org/10.1007/BF01240355 | Propagator bounds in a background gauge field; gauge-fixing and regular field configurations. |
| T. Balaban, *The variational problem and background fields in renormalization group method for lattice gauge theories*, Comm. Math. Phys. 102 (1985) | https://doi.org/10.1007/BF01229381 | Variational control of background fields in the RG step. |
| T. Balaban, *Renormalization group approach to lattice gauge field theories I: generation of effective actions in a small field approximation and coupling constant renormalization in four dimensions*, Comm. Math. Phys. 109 (1987) | https://doi.org/10.1007/BF01215223 (PDF: https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-109/issue-2/Renormalization-group-approach-to-lattice-gauge-field-theories-I-Generation/cmp/1104116842.pdf) | Builds effective actions in a small-field region and shows coupling renormalization in 4D. |
| T. Balaban, *Renormalization group approach to lattice gauge field theories II: cluster expansions*, Comm. Math. Phys. 116 (1988) | https://doi.org/10.1007/BF01239022 | Cluster expansions for the RG-transformed gauge theory. |
| scottnarmstrong/balaban-lean | https://github.com/scottnarmstrong/balaban-lean | Lean 4 formalization in progress of Balaban's RG for O(N) spin models (1995–1999 papers). Relevant method, not gauge fields. |
| MathePhysics/4D_Wilson_Loop_RG | https://github.com/MathePhysics/4D_Wilson_Loop_RG | Tries to extend Balaban's method to continuum limits of renormalised Wilson loops. README says the proof is believed to be LLM-generated. Unrefereed. |

## E. Stochastic quantization of Yang–Mills

| Source | Link | Contributes |
|---|---|---|
| A. Chandra, I. Chevyrev, M. Hairer, H. Shen, *Stochastic quantisation of Yang–Mills–Higgs in 3D*, Invent. Math. 237 (2024) | https://arxiv.org/abs/2201.03487 and https://doi.org/10.1007/s00222-024-01264-2 | State space of distributional connections, quotient by gauge orbits, local-in-time solutions of the renormalised stochastic YM–Higgs flow via regularity structures; gauge-covariant renormalisation. |
| I. Chevyrev, *Stochastic quantisation of Yang–Mills* (review, arXiv:2202.13359) | https://arxiv.org/abs/2202.13359 | Unified review of 2D and 3D stochastic Yang–Mills results and open problems. |
| I. Chevyrev & H. Shen, *Uniqueness of gauge covariant renormalisation of stochastic 3D Yang–Mills–Higgs*, Arch. Ration. Mech. Anal. (2026) | https://doi.org/10.1007/s00205-025-02163-3 | Proves the mass renormalisation that gives gauge-covariant 3D YM–Higgs solutions is unique. |
| I. Chevyrev & H. Shen, *Invariant measure and universality of the 2D Yang–Mills Langevin dynamic*, Comm. Pure Appl. Math. (2026) | https://onlinelibrary.wiley.com/doi/full/10.1002/cpa.70043 | Proves the 2D Yang–Mills measure is invariant for the renormalised Langevin dynamic; universality across Wilson, Villain and Manton lattice approximations. |
| *A stochastic analysis approach to lattice Yang–Mills at strong coupling*, Comm. Math. Phys. (2022) | https://doi.org/10.1007/s00220-022-04609-1 | Langevin dynamics, ergodicity, functional inequalities, large-N limit and mass gap for lattice Yang–Mills at strong coupling. |
| *A scaling limit of SU(2) lattice Yang–Mills–Higgs theory* (arXiv:2401.10507) | https://arxiv.org/abs/2401.10507 | In any d ≥ 2, a simultaneous weak-coupling/Higgs limit converges to a massive Gaussian field. First non-abelian lattice gauge scaling limit above 2D and a rigorous Higgs mass-generation result. Non-Gaussian limit is open. |

## F. Cluster expansions, Dobrushin uniqueness, lattice statistical mechanics

| Source | Link | Contributes |
|---|---|---|
| R. Kotecký & D. Preiss, *Cluster expansion for abstract polymer models*, Comm. Math. Phys. 103 (1986) | https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-103/issue-3/Cluster-expansion-for-abstract-polymer-models/cmp/1104114796.pdf | Convergence criterion for polymer (contour) cluster expansions. Used for strong-coupling gauge theory and Higgs models. |
| S. Friedli & Y. Velenik, *Statistical Mechanics of Lattice Systems: a Concrete Mathematical Introduction* (CUP, 2017) | https://www.unige.ch/~velenik/smbook/index.html | Free book. Chapters on the cluster expansion, Dobrushin uniqueness, correlation inequalities, reflection positivity. |
| R. L. Dobrushin, *Prescribing a system of random variables by conditional distributions*, Theory Probab. Appl. 15 (1970) | Journal citation only | Dobrushin uniqueness theorem: weak dependence gives a unique Gibbs measure and decay of correlations. Basis of strong-coupling mass-gap proofs. |

## G. Lower-dimensional and abelian cases

| Source | Link | Contributes |
|---|---|---|
| B. K. Driver, *YM₂: continuum expectations, lattice convergence, and lassos*, Comm. Math. Phys. 123 (1989) | Journal citation only | Rigorous continuum limit and expectations for 2D Yang–Mills. |
| T. Lévy, *Yang–Mills measure on compact surfaces*, Mem. Amer. Math. Soc. 166 (2003) | Journal citation only | Construction of the Yang–Mills measure on compact surfaces for compact structure groups. |
| D. Brydges, J. Fröhlich, E. Seiler, *On the construction of gauge quantized fields* I (1979–1981 series) | https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/FROHLICH/1978-1980/P_78_237/P_78_237_web.pdf | Construction of the 2D abelian Higgs model; diamagnetic inequalities and mass generation (Higgs mechanism). |
| *Mass gap in weakly coupled abelian Higgs on a unit lattice*, Ann. Henri Poincaré (2019) | https://doi.org/10.1007/s00023-019-00840-0 | Power-series cluster expansion; proves a mass gap in a weakly coupled lattice abelian Higgs model in d ≥ 2 for the field-strength observable. |
| *Osterwalder–Schrader axioms for scalar QED in the Higgs phase* (preprint, 2026) | https://hexagonmath.org/pdf/2611.00321v2 and https://github.com/marikgoldstein/scalar-qed-existence | 3D lattice abelian Higgs model in unitary gauge: infinite-volume states, reflection positivity, OS0–OS3, weak OS4. Preprint; not yet peer reviewed. |
| *Three-dimensional Abelian and non-Abelian gauge Higgs theories* (arXiv:2410.05823) | https://arxiv.org/abs/2410.05823 | Review of what lattice 3D gauge–Higgs models show. |

Note: pure 2D Yang–Mills is constructed rigorously and has an area law, but it has no local propagating gluons. It does not test the 4D mass-gap mechanism.

## H. Formalization repositories (Lean 4 / Coq)

| Source | Link | Contributes |
|---|---|---|
| leanprover-community/mathlib4 | https://github.com/leanprover-community/mathlib4 | Base Lean 4 mathematics library used by the formalization repos below. |
| mrdouglasny/lgt | https://github.com/mrdouglasny/lgt | Lean 4. Lattice Yang–Mills mass gap at strong coupling for d ≥ 2, N ≥ 3, U(n), via Dobrushin uniqueness (Chatterjee, Ch. 16). Headline theorems reported with zero sorries and zero project axioms. Strong coupling only. |
| mrdouglasny/reflection-positivity | https://github.com/mrdouglasny/reflection-positivity | Lean 4. Osterwalder–Schrader reflection positivity, chessboard estimates, pre-Hilbert construction, transfer-matrix gap to variance bound. |
| mrdouglasny/OSforGFF | https://github.com/mrdouglasny/OSforGFF | Lean 4. Massive Gaussian free field in d = 4 as a measure on S'(R^d); all five OS axioms proved. |
| xiyin137/OSreconstruction | https://github.com/xiyin137/OSreconstruction | Lean 4. Osterwalder–Schrader reconstruction theorem, checked by Lean Comparator. |
| consensusframework/yang-mills-mass-gap | https://github.com/consensusframework/yang-mills-mass-gap | Lean 4 library LatticeGauge: Wilson action, Gibbs measure, gauge and translation invariance, Haar probability on U(n), β = 0 product state, Kotecký–Preiss polymer expansion with explicit constants. Finite-volume strong-coupling theory. |
| Shariq81/yang-mills-mass-gap | https://github.com/Shariq81/yang-mills-mass-gap | Coq 8.18. 41 frozen propositions with coqchk verification. 4D SU(2) lattice gauge theory at strong coupling: clustering, area law, infinite-volume limit, reflection positivity, transfer positivity. |
| bharathsrivats/fisher-lorentz-formalization | https://github.com/bharathsrivats/fisher-lorentz-formalization | Lean 4. Wilson area law and exponential clustering at strong coupling without cluster expansion; Fisher–Lorentz identities; prototype Lean statement of the Yang–Mills problem. |
| Deicyde/QFT | https://github.com/Deicyde/QFT | Lean 4 QFT formalization roadmap built around the Jaffe–Witten problem description. |
| scottnarmstrong/balaban-lean | https://github.com/scottnarmstrong/balaban-lean | Lean 4. In-progress formalization of Balaban's low-temperature RG for O(N) spin models. |

## I. Lattice simulation software and datasets

### Software

| Tool | Link | Contributes |
|---|---|---|
| Grid | https://github.com/paboyle/Grid | Portable C++ lattice QCD library (SIMD, MPI, GPU). Good base for pure-gauge SU(2)/SU(N) simulations. |
| GPT | https://github.com/lehner/gpt | Python measurement toolkit built on Grid. |
| QUDA | https://github.com/lattice/quda | GPU library for lattice QCD: Dirac operators, solvers, HMC routines. |
| Chroma | https://github.com/JeffersonLab/chroma | Lattice field theory package built on QDP++. |
| MILC | https://github.com/milc-qcd/milc_qcd | MILC collaboration SU(3) lattice QCD code. |
| SIMULATeQCD | https://github.com/LatticeQCD/SIMULATeQCD | Multi-GPU lattice QCD framework (MIT license). |
| openQCD | https://luscher.web.cern.ch/luscher/openQCD/ | High-performance lattice QCD simulation programs (HMC, SMD). No GitHub repo. |
| Bridge++ | https://bridge.kek.jp/Lattice-code/ | C++ lattice gauge theory code set (KEK). No GitHub repo. |
| HiRep | https://github.com/claudiopica/HiRep | Lattice simulations with higher representations. |
| Qlattice | https://github.com/jinluchang/Qlattice | C++17 lattice QCD library with Cython/Python interface. |
| QEX | https://github.com/jcosborn/qex | Nim lattice field theory framework; U(1), SU(2..4) in any dimension. |
| HILA | https://github.com/CFT-HY/HILA | C++ lattice field theory framework for HPC. |

### Datasets and data grids

| Dataset | Link | Contributes |
|---|---|---|
| International Lattice Data Grid (ILDG) | https://ildg.net and https://hpc.desy.de/ildg | Federated public gauge-configuration ensembles (QCDml metadata; ILDG 2.0). |
| Japan Lattice Data Grid (JLDG) public data | https://jldg.org/ildg-data/ | Public ensembles incl. JLQCD (2+1 flavor, Dec 2025), PACS, PACS-CS, Yamazaki et al. |
| NERSC Gauge Connection | http://qcd.nersc.gov | US archive interface for lattice gauge ensembles (older service). |
| Lattice studies of Sp(4) gauge theory — data release (Zenodo) | https://doi.org/10.5281/zenodo.6637515 | Raw logs, HDF5 data, spectrum fit parameters for an Sp(4) lattice study. Example of a reproducible lattice data release. |

Most ILDG/JLDG ensembles are SU(3) with dynamical fermions. There is no curated public pure SU(2) or SU(3) glueball-mass dataset for the mass-gap problem; generate small pure-gauge ensembles locally with Grid or Qlattice.

## J. Repositories and preprints that claim a complete proof (unrefereed)

These claim results on the full 4D continuum mass gap or on its central missing step.
None is accepted by the Clay Institute or by a peer-reviewed journal. Treat each as a
claim to audit: read the exact theorem, check for axioms or `sorry`, and check whether
the result is continuum, infinite-volume, and has a positive gap.

| Repo / preprint | Link | Claim |
|---|---|---|
| umpolungfish/yang-mills-lean4 | https://github.com/umpolungfish/yang-mills-lean4 | Claims `unified_clay_yang_mills` for all N ≥ 2, with explicit mass gap 2·log(52/27) and a six-stage Lean proof spine. |
| anaxia-research/4Y-M | https://github.com/anaxia-research/4Y-M | Claims a mass gap for 4D SU(2) YM in every Wightman continuum limit, conditional on a pressure bound (P); claims an exact-arithmetic box certificate. |
| ColinBundschu/mass-gap | https://github.com/ColinBundschu/mass-gap | Manuscript plus Lean; aims at a positive lattice mass gap over every compact simple group and a continuum construction. |
| lluiseriksson/THE-ERIKSSON-PROGRAMME | https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME | Large Lean 4 program: polymer expansions, area laws, 4D D₄ reflection-positive architecture, Dobrushin bounds, Balaban RG estimates. |
| guihao0728ster/Yang-Mills-Existence-Mass-Gap | https://github.com/guihao0728ster/Yang-Mills-Existence-Mass-Gap | Six claimed independent proofs (ERG, analytic continuation, five-loop, heat kernel, etc.). |
| MathePhysics/4D_Wilson_Loop_RG | https://github.com/MathePhysics/4D_Wilson_Loop_RG | Claims a continuum limit of renormalised Wilson loops via Balaban's method; README states the proof is believed to be LLM-generated. |
| *Yang–Mills Mass Gap in 4D: Lattice SU(N) ...* (preprint, Oct 2026) | https://hexagonmath.org/2610.00341v3 | Claims a unique infinite-volume state and mass gap at strong coupling, plus a one-cube estimate that would give a gap to every continuum limit; says the estimate along the continuum tuning remains open. |

## Not found

- No accepted proof of the full problem exists. Clay still lists Yang–Mills as unsolved.
- No public, ready-to-run dataset of pure-gauge SU(2) or SU(3) configurations with glueball correlators was found.
- No formalization repo was found that proves the 4D continuum construction and mass gap and passes independent peer review.
