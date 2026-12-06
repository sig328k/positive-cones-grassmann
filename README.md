# Positive cones on Grassmann algebras

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24908541.svg)](https://doi.org/10.5281/zenodo.24908541)

This repository contains the paper

> **Positive cones on Grassmann algebras: a positive Nagata–Higman theorem and the rank of positive infinitesimals**
> Kiyomasa Mitsuya ([ORCID 0009-0006-8408-250X](https://orcid.org/0009-0006-8408-250X)), December 2026

together with a complete **Lean 4 / Mathlib formalization** of its main results.

## Contents

| Path | Content |
|---|---|
| `paper/positive_cones_grassmann.pdf` (`.tex`) | Paper, English version |
| `paper/positive_cones_grassmann_ja.pdf` (`.tex`) | Paper, Japanese version (日本語版) |
| `lean/` | Lean 4 formalization (Lean v4.36.0, Mathlib v4.36.0) |
| `lean/README.md` | Correspondence table between the paper and the Lean files (in Japanese) |

## Main results

* **Theorem A (positive Nagata–Higman theorem).** If $x^N = 0$ for all $x$ in a subspace $L$, then for every positive cone $P$, any product of $N$ elements of $P \cap L$ vanishes.
* **Theorem B.** In the Grassmann algebra $\Lambda_n$, products of $\lceil n/2 \rceil + 1$ positive nilpotent elements vanish; this is sharp, the positive rank is $\rho(n) = \lceil n/2 \rceil$, and $\Lambda_n$ is totally orderable iff $n \le 1$.
* **Theorem C.** On a local algebra $\mathbb{R} \oplus \mathfrak{n}$ the body is monotone for every $\mathbb{R}$-cone, and $\mathbb{R}$-cones correspond to pairs $(K, P_0)$; complete classification for the dual numbers.
* **Theorem D.** $\mathrm{Cl}_{p,q}$ admits a non-trivial $\mathbb{R}$-cone iff $(p,q) \notin \{(0,1),(0,2)\}$.

## Lean formalization

All lemmas, propositions, theorems and corollaries of Sections 2–6 (plus Remark 3.2 (2), (3), Remark 4.3, Example 5.5 and the bound on $\delta(n)$) are formalized **without `sorry`**.
Not formalized: the Kuzmin/Razmyslov bounds quoted in Remark 3.2 (2), Remark 6.3, Remark 5.8 (interpretation) and the open problems of Section 7.

### Build

```bash
# install elan (the Lean version manager) first: https://github.com/leanprover/elan
cd lean
lake exe cache get   # download prebuilt Mathlib (a few minutes)
lake build
lake env lean AxiomsCheck.lean   # main theorems use only propext, Classical.choice, Quot.sound
```

The GitHub Actions workflow in `.github/workflows/lean.yml` runs the same steps on every push.

| Lean file | Paper |
|---|---|
| `Basic.lean` | Eq. (1), Lemmas 2.1, 2.2 |
| `NagataHigman.lean` | Theorem 3.1 (Theorem A) |
| `NHRemarks.lean` | Remark 3.2 (2), (3) |
| `Symmetrization.lean` | Proposition 3.3 |
| `Body.lean` | Theorem 4.1 |
| `Decomposition.lean` | Theorem 4.2 (Theorem C) |
| `BodyCone.lean` | Remark 4.3 |
| `DualNumbers.lean` | Theorem 4.4 |
| `GrassmannNil.lean`, `Grassmann.lean` | Lemma 2.3, Theorem 5.1 (Theorem B(i)) |
| `GrassmannRank.lean` | Lemma 2.3 (sharpness), Corollaries 5.2, 5.3 |
| `GrassmannTwo.lean` | Corollary 5.4 |
| `Example65.lean` | Example 5.5 |
| `Construction.lean`, `Tilting.lean` | Theorem 5.6, Corollary 5.7 (Theorem B(ii), (iii)) |
| `Delta.lean` | Upper bound for $\delta(n)$ in Problem 7.2 |
| `DivisionAlgebras.lean` | Lemma 6.1 |
| `Clifford.lean`, `CliffordClassification.lean` | Theorem 6.2 (Theorem D) |

(`Example65.lean` keeps its name from an earlier numbering of the paper, where this was Example 6.5.)

## License

* Lean code: [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0) — see `LICENSE`.
* Paper (PDF and LaTeX source): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) — see `paper/LICENSE`.

## How to cite

Please cite the Zenodo archive:

> Kiyomasa Mitsuya, *Positive cones on Grassmann algebras: a positive Nagata–Higman theorem and the rank of positive infinitesimals* (paper and Lean 4 formalization), Zenodo, 2026. https://doi.org/10.5281/zenodo.24908541

Machine-readable citation metadata is in `CITATION.cff`.

## Use of AI

This work was carried out with extensive use of the AI assistant Claude (Anthropic): for developing and checking the proofs, searching the literature, drafting and translating the paper, and writing the Lean formalization. The author has checked all of the material and takes full responsibility for it. The Lean formalization gives a machine check of the main proofs that does not depend on trusting either the author or the AI (up to the correctness of the formal statements).
