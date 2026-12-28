# Strong Enough Repulsion Gathers Any Fixed Number of Holes in the Hubbard Model into One Ferromagnetic Region

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/QFPLX.JKBDS  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25714978  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25587909

## Abstract

When a few electrons are taken out of an antiferromagnet with strong repulsion, do the empty sites, called holes, gather in one place? Visscher in 1974 and Emery, Kivelson and Lin in 1990 proposed that the crystal separates into an antiferromagnet and a ferromagnet that is rich in holes. We study the Hubbard model on the square and the simple cubic lattice, and prove that all holes of a ground state lie in one connected region, whose place need not be fixed. This holds for any fixed number of holes in the limit of strong repulsion, on periodic crystals with an even side proportional to a fixed power of the repulsion. Nearly all neighboring spins in this region are parallel, and the other spins have the exchange energy of an antiferromagnet without holes. Any two groups of holes of fixed sizes bind at strong enough repulsion on large crystals, which was known for two single holes. A fixed density of holes at a fixed repulsion is not covered. The main step is geometric: two separate regions could be moved until they touch, and joining them there would lower the energy.

## Lean 4 Verification

Lean 4 checked the proofs of Theorems 1.1, 1.2, 1.4 and 1.5 and Corollary 1.3. All five use only Lean’s three standard axioms. No outside results are assumed. The command `lake comparator` compared the proofs with the five formal statements. The independent checker nanoda 0.4.32 also checked the exported proof library.

The proofs cover the centered energy limits for the Hubbard and projected t-J models, connected essential support of continuum minimizers, binding, joint subsequential position and exchange limits, and probabilistic cube containment (with the additional volume bound for Hubbard ground states in Theorem 1.5). The proof allows the region to fill the torus; it does not establish that this occurs at high density. See [the statements and their scope](lean/README.md), [the reading guide](lean/WHAT_TO_READ.md), and [the claim map](lean/CLAIM_MAP.tsv).

Lean 4 source: https://github.com/david44hello/paper_one-connected-region-hubbard-model/tree/main/lean

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_one-connected-region-hubbard-model/

## Contents

- `paper/one_connected_region_hubbard_model_v3.pdf`: the paper (v3, 33 pages).
- `paper/one_connected_region_hubbard_model_v3.tex`: its LaTeX source.
- `paper/fig_region.pdf, paper/fig_energy.pdf, paper/fig_contact.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_one-connected-region-hubbard-model/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 12:57:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982004** (`2026-12-28 13:13:12 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
