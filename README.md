# Strong Enough Repulsion Gathers Any Fixed Number of Holes in the Hubbard Model into One Connected Ferromagnetic Region

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/QFPLX.JKBDS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25690305  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25587909

## Abstract

Emery, Kivelson and Lin proposed in 1990 that a lightly doped antiferromagnet separates into two phases, one that contains all the holes and an antiferromagnet without holes. We prove this for the Hubbard model with nearest neighbor hops on the square and the simple cubic lattice (d = 2 and d = 3) at large repulsion U, in the following sense. Let R = (U/4)^(1/(d+2)), and consider j holes in the half-filled model on a torus of side ℓR, for any fixed j and ℓ. So the density of the holes is any fixed number in units of R^(-d). In the limit U → ∞ all holes of a ground state lie in one connected region, which at high density can be the whole torus. This region is ferromagnetic: the pairs of neighboring spins in it are in triplet states, apart from a vanishing fraction of them, and the direction of the spins may still turn slowly across it. The spins in the rest of the lattice have the exchange energy of the antiferromagnet. If the density of the holes is at most a fixed multiple of R^(-d), then all holes lie, with a probability close to one, in one cube whose volume is at most a fixed multiple of the volume of the optimal region. This holds on tori of every larger size for the t-J model that belongs to the Hubbard model, and up to a size that is a power of U for the Hubbard model itself. Moreover any number of holes binds, which was known for two holes: the energy of j + k holes is lower than that of j holes and k holes far from each other, by a positive multiple of R^(-2). How large U has to be depends on the number of the holes, so this is not a statement at a fixed U in the thermodynamic limit. For the proof we show that the energy of the holes is given by a problem in the continuum, where j free fermions move in a region in which the direction of the spins may turn, and they pay for the volume of the region and for the turning. The constant in front of the energy of the turning is given by a resistor network, it is 1/(π - 1) on the square lattice. If the optimal region had two parts, they could be moved until they touch, and a small ball could be opened at the contact. This lowers the kinetic energy by more than the volume costs, because at the contact the wave functions of the holes are asymptotically linear functions of the distance from a plane, and the direction of the spins is asymptotically constant.

## Lean 4 Verification

Lean 4 checked the proofs of Theorems 1.1, 1.2, 1.4 and 1.5 and Corollary 1.3. All five use only Lean’s three standard axioms. No outside results are assumed. The command `lake comparator` compared the proofs with the five formal statements. The independent checker nanoda 0.4.32 also checked the exported proof library.

The proofs cover the centered energy limits for the Hubbard and projected t-J models, connected essential support of continuum minimizers, binding, joint subsequential position and exchange limits, and probabilistic cube containment (with the additional volume bound for Hubbard ground states in Theorem 1.5). The proof allows the region to fill the torus; it does not establish that this occurs at high density. See [the statements and their scope](lean/README.md), [the reading guide](lean/WHAT_TO_READ.md), and [the claim map](lean/CLAIM_MAP.tsv).

Lean 4 source: https://github.com/david44hello/paper_one-connected-region-hubbard-model/tree/main/lean

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_one-connected-region-hubbard-model/

## Contents

- `paper/one_connected_region_hubbard_model_v2.pdf`: the paper (v2, 25 pages).
- `paper/one_connected_region_hubbard_model_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `THIRD_PARTY/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `THIRD_PARTY/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (1320 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 14:41:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981853** (`2026-12-27 14:47:45 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:12:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (1320 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 21:28:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 15:29:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981863** (`2026-12-27 15:48:37 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
