# Freitas and Gama's (2025) Growing Gap Conjecture Holds for Convex Domains

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/JMRZQ.SLGXT  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25661361

## Abstract

List the Dirichlet eigenvalues λ_j and, when the Neumann spectrum is discrete, the Neumann eigenvalues μ_j of the Laplacian on a bounded domain in increasing order with multiplicity. Freitas and Gama conjectured in 2025 that the Neumann index can run ahead of the Dirichlet index by a growing amount p while μ_(j+p) ≤ λ_j still holds for every j: by a constant times j^(1−1/d) on every bounded domain in dimension d, with a constant depending only on d (Conjecture 1), and by an absolute constant times P √(j/(π V)) on every convex planar domain of perimeter P and area V (Conjecture 2). We prove Conjecture 2, and Conjecture 1 for convex domains, both with strict inequality. More precisely, for every bounded nonempty open convex set of volume V and surface area P in dimension d ≥ 2 and every j ≥ 1 we have μ_(j+p) < λ_j with p = ⌊c'_d P (j/V)^(1−1/d)⌋, where c'_d > 0 depends only on d. The power of j is optimal. The inequality follows from a bound for the counts on these sets: at every energy k² ≥ λ_1, k > 0, the number of Neumann eigenvalues strictly below k² exceeds the number of Dirichlet eigenvalues at most k² by at least c_d P k^(d−1), where c_d > 0 depends only on d. Conjecture 1 for arbitrary bounded domains remains open. On more general sets the Neumann count is the rank of the spectral projection of the Neumann Laplacian strictly below k², which may be infinite. With this count, for each fixed bounded nonempty open set of finite perimeter the difference is at least a positive constant times k^(d−1) at all frequencies k > 0, with a constant depending on the set. For fixed H > 0 and every bounded nonempty open set of volume V between two parallel hyperplanes at distance H/k the difference is at least c_(d,H) V k^d, where c_(d,H) > 0 depends only on d and H. The proof estimates the trace norm of the plane-wave operator of Safarov by pairing its boundary representation with its volume representation. Removing directions close to tangency converts this estimate into a lower bound for the number of its positive eigenvalues.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_growing_gap_convex_domains/tree/main/lean

Six Lean declarations cover Theorems 1.1, 1.2, and 1.3, the two normalized shifts on convex sets (Conjecture 2 and the convex case of Conjecture 1), and sharpness on the open unit cube, verified in Lean 4 with `lake comparator` against `lean/RegistryChallenge.lean` and independently checked with `nanoda 0.4.32`. All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed. The [Lean overview](lean/README.md) explains the variational definitions, results, and checks, and the [claim map](lean/CLAIM_MAP.tsv) lists all six declarations.

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_growing_gap_convex_domains/

## Contents

- `paper/growing_gap_convex_domains_v2.pdf`: the paper (v2, 8 pages).
- `paper/growing_gap_convex_domains_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)).
- `LICENSE`, `NOTICE`, `third_party/`: license terms and preserved third-party attributions.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see [LICENSE](LICENSE)).
- Earlier grants and third-party terms are preserved (see [NOTICE](NOTICE), [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md), and `third_party/`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_growing_gap_convex_domains/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_growing_gap_convex_domains/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (2394 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-28 08:09:31 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-28 08:09 UTC`
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_growing_gap_convex_domains/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_growing_gap_convex_domains/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:35:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981706** (`2026-12-26 16:50:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_growing_gap_convex_domains/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_growing_gap_convex_domains/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 13:40:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982008** (`2026-12-28 13:55:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
