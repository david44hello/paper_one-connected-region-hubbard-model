<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the five compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_one-connected-region-hubbard-model/
<!-- LIVE-LINKS-END -->

# Strong Enough Repulsion Gathers Any Fixed Number of Holes in the Hubbard Model into One Connected Ferromagnetic Region

Theorem numbers as in version 1 of the paper.

The four theorems and one corollary in Section 1 have direct Lean proofs. The supporting results of Sections 2–6 are in the library. There are no assumed outside results, custom axioms or unchecked computations in the proofs.

[Version 1 of the paper](https://doi.org/10.5281/zenodo.25587910) is by Dave Goel. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_one-connected-region-hubbard-model).

## The two energies and the limiting variational problem

On the square (d = 2) and simple cubic (d = 3) lattices take even L ≥ 4, unit hopping, repulsion U > 0 and N = L^d. For 0 ≤ h ≤ N, E_h is the total ground energy of hopping plus (U/2) times the sum of (n_x−1)² with N−h electrons. F_h is the total ground energy of projected hopping minus J times the sum of the bond singlet projections with no double occupation and h holes. Each nearest-neighbor bond occurs once, J = 4/U and R = (U/4)^(1/(d+2)). Use the shifted energies X_h = E_h−E_0−h(U/2−2d) and Y_h = F_h−F_0+2dh.

The continuum costs e_j and e_j^ℓ are the infima of the energy in (1.1) on Euclidean space and the flat torus of side ℓ > 0, respectively. The j H¹ spinors are orthonormal in L² for physical volume, of total mass ℓ^d on the torus. They have pointwise rank at most one almost everywhere. For the real infimum require finite volume of the positive set and integrable kinetic density. The energy integrates the squared derivatives parallel to their common line and α_d times the squared orthogonal derivatives over the positive set. It adds a times the volume of that set. Here a is the limit of −F_0/(JN) through even sides. The coefficient α_d = (1−γ_d)/(1+γ_d) uses γ_2 = 1−2/π and γ_3 = G(0) − G(2e₁), with G the Green function for the positive lattice Laplacian 6I minus adjacency. For unit ball volume τ_d, put A = τ_d/(2π)^d, κ_d = (a(1+d/2)/A)^(2/(d+2)) and ρ∗ = A κ_d^(d/2).

## The five compared results

### Theorem 1.1 · `HubbardRegion.Paper.theorem_1_1`

For each fixed integer j ≥ 1 both continuum infima are attained. As R tends to infinity, R²X_j and R²Y_j both converge to e_j when L/R tends to infinity and to e_j^ℓ when L/R tends to ℓ > 0.

### Theorem 1.2 · `HubbardRegion.Paper.theorem_1_2`

For each j ≥ 1 every minimizer in either geometry has compact connected essential support equal almost everywhere to its positive set. In Euclidean space e_(j+k) < e_j + e_k for all integers j,k ≥ 1.

### Corollary 1.3 · `HubbardRegion.Paper.corollary_1_3`

For each fixed j,k ≥ 1 there are g,R₀ > 0 such that R ≥ R₀ and even L ≥ 4 with L ≥ R₀ R imply E_j + E_k − E_(j+k) − E_0 ≥ g/R² and the same bound for F. The thresholds ensure j+k ≤ N.

### Theorem 1.4 · `HubbardRegion.Paper.theorem_1_4`

Fix j ≥ 1 and ℓ > 0. On each even torus of side L ≥ 4 require j ≤ N. Take pure or mixed Hubbard ground states with N−j electrons or projected ground states with j holes. As R tends to infinity and L/R tends to ℓ, the probability of any double occupation tends to zero. Along one subsequence there is a mixture m of symmetric j-point laws p. For m-almost every p the intensity has a density of mass j, positive almost everywhere on its support Σ_p, the connected support of a continuum minimizer on that torus. All points lie in Σ_p almost surely. For every symmetric continuous real-valued position test G, the position expectation tends to the m-average of p(G). For every continuous real-valued spatial test f, the joint expectation of G with the singlet sum weighted by the endpoint average of f and divided by R^d tends to the m-average of the product p(G) · a · ∫_{Σ_pᶜ} f. Positions use the factor ℓ/L. Both the position observable and the joint position-exchange observable vanish on double occupation.

### Theorem 1.5 · `HubbardRegion.Paper.theorem_1_5`

One C > 0 depending only on d works for all j ≥ 1. Write D = C j^(1/d). All cubes are closed and parallel to the axes, with wraparound allowed on a torus. For ℓ ≥ D, e_j^ℓ = e_j. Every Euclidean minimizer and every such torus minimizer has support in a cube of side D/4 and support volume within C j^(1−1/(2d)) of j/ρ∗. For each fixed j and ζ > 0 there are R₀,ε > 0. If R ≥ R₀, L ≥ D R and j ≤ N, in any projected j-hole state of energy at most F_j + ε/R², with probability at least 1−ζ there exists a cube of side D R/2 containing all j holes. The cube can depend on the observed configuration. Under the additional condition L^d ≤ ε U²/R² the joint event of no double occupation and such containment has probability at least 1−ζ in any Hubbard ground state with N−j electrons.

## Scope

The proof allows the region to fill the torus. It does not establish that this occurs at high density.

The limits keep the number of holes fixed while the repulsion grows. The estimates allow the threshold to depend on that number. The position and exchange laws concern a mixture on a subsequence. The region can vary with the component, and the model allows the spin direction to turn. The cube bounds give containment without prescribing the shape. Numerical approximations, historical claims and interpretations beyond the mathematical statements are outside the formalization.

## How to verify the proofs

Install Lean 4 through [elan](https://github.com/leanprover/elan) and have Python 3, Bash, Git and GNU coreutils available. From this folder run

```bash
./scripts/check.sh
```

The script checks the statement manifest, scans the Lean sources, builds the library and solution, and checks the axioms of the declarations in [the claim map](CLAIM_MAP.tsv). The last line on success is `PASS Build, source scan and mapped declaration audit.`

To compare the proofs with the statements, run

```bash
lake comparator
```

[RegistryChallenge.lean](RegistryChallenge.lean) gives the five statements with open proof bodies. [RegistrySolution.lean](RegistrySolution.lean) imports [the five direct applications](HubbardRegion/Paper/Statements.lean) of the results in [HubbardRegion](HubbardRegion.lean). The proof library does not import the challenge. [PrintAxioms.lean](PrintAxioms.lean) displays the five declarations and their axiom dependencies.

The [guide](WHAT_TO_READ.md) identifies the earlier lattice proofs by Dave Goel and the parts adapted from work by Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi and Amélie Loher, from the Sobolev calculus in [openai/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2), and from Mathlib. See also [NOTICE](../NOTICE).

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean work and documentation. See [LICENSE](../LICENSE).

The earlier files and portions from revision 595efa3b and the outside sources listed by path in NOTICE retain their original Apache-2.0 terms.
