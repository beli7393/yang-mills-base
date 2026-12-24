# Yang–Mills Existence and Mass Gap: mathematical base

Status date: 2026-12-24. **The problem is open.** This repository is a linked
source list and a gap map. It is not a proof.

## The problem in brief

The Clay Mathematics Institute asks: for every compact simple gauge group G,
prove that a non-trivial quantum Yang–Mills theory exists on R^4 and has a
mass gap Δ > 0. "Exists" means it satisfies axioms at least as strong as the
Wightman or Osterwalder–Schrader axioms, has local gauge-invariant fields,
and agrees with asymptotic freedom at short distances. "Mass gap" means the
Hamiltonian spectrum has no values in (0, Δ) above the vacuum.

## What this repository contains

- [sources.md](sources.md) — structured list of open repositories, papers,
  software, and datasets with links and what each contributes. It covers gauge
  theory, constructive QFT, lattice gauge theory, renormalization, cluster
  expansions, stochastic quantization, lower-dimensional and abelian cases,
  Osterwalder–Schrader axioms, and formalization repositories.
- [gap-map.md](gap-map.md) — the proof broken into ten pieces, with the sources
  that cover each piece and an honest status for each.

## What is known, in one screen

- 2D Yang–Mills is constructed rigorously. It has no local propagating gluons.
- Abelian Higgs models have rigorous mass generation in 2D, and weak-coupling
  mass-gap results in lattice models.
- Stochastic quantization gives local, gauge-covariant solutions in 2D and 3D
  (Chandra–Chevyrev–Hairer–Shen 2024). It has not produced 4D Yang–Mills.
- Lattice strong-coupling expansions prove a mass gap and clustering for small
  coupling, in finite and infinite volume. This is not the continuum regime.
- Balaban's renormalization group program gives partial control in 4D at weak
  coupling. The full continuum construction is still missing.
- Several 2026 repositories claim a complete machine-checked 4D proof. None is
  accepted by Clay or by peer review. A 30 Nov 2026 status note says the mass
  gap is not claimed.

## The missing link

Uniform control of the 4D continuum limit at weak coupling that keeps
reflection positivity, gives gauge-invariant local fields, and keeps a positive
mass gap uniform in the volume. No source in this list closes that gap.

## Sources for the problem statement

- Jaffe & Witten, official Clay description: https://claymath.org/wp-content/uploads/2022/06/yangmills.pdf
- Clay problem page: https://www.claymath.org/millennium/yang-mills-the-maths-gap
- Nature Reviews Physics review (2026): https://www.nature.com/articles/s42254-025-00909-2
