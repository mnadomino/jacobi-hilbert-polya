# A Hilbert–Pólya Operator from the Jacobi Theta Kernel

**[Project website](https://mnadomino.github.io/jacobi-hilbert-polya/) · [Interactive proof map](https://mnadomino.github.io/jacobi-hilbert-polya/proof-map.html#proof-node-weil) · [Reader’s guide](https://mnadomino.github.io/jacobi-hilbert-polya/guide.html)**

This project constructs a self-adjoint operator with compact resolvent from translates of a differentiated Jacobi theta function. The construction starts with the kernel, without supplying a list of zeta zeros. Its spectrum first recovers the **signed radii** of the zeros of the completed zeta function in the spectral variable. A zero pair of order *m* contributes *m* independent eigenvectors at each sign.

The distinction between a radius and a zero matters. For a complex parameter *z*, the two numbers ±|*z*| recover the pair ±*z* only when *z* is real. We use [OpenAI’s arithmetic comparison](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) to establish that reality. The resulting spectral identification gives the normalized Fredholm determinant on one even copy and the Weil explicit formula as a Hilbert space trace on both signed copies.

## Explore the proof

[![Interactive proof map with the Weil explicit formula selected](docs/proof-preview.png)](https://mnadomino.github.io/jacobi-hilbert-polya/proof-map.html#proof-node-weil)

The map connects 18 steps. Purple marks the Jacobi construction, orange marks OpenAI’s arithmetic inputs and green marks the identification and conclusions. Choose a step to see its dependencies and open the corresponding passages in both manuscripts or inspect the Lean declarations. On GitHub Pages, Lean links jump to the declaration line on `main`. Offline they point to local source files with line numbers shown in the panel.

## Start here

| Resource | What to look for |
| --- | --- |
| **A Simplified Reader’s Guide** · [PDF](https://mnadomino.github.io/jacobi-hilbert-polya/paper/jacobi-overview.pdf) · [Interactive guide](https://mnadomino.github.io/jacobi-hilbert-polya/guide.html) | Explore the signed radii, eigenvalue counts and prime powers. |
| **Short paper** · [PDF](https://mnadomino.github.io/jacobi-hilbert-polya/paper/hilbert-polya-short-proof.pdf) · [HTML](https://mnadomino.github.io/jacobi-hilbert-polya/paper/hilbert-polya-short-proof.html) | The construction and main argument in 14 pages. |
| **Technical proof** · [PDF](https://mnadomino.github.io/jacobi-hilbert-polya/paper/hilbert-polya-technical-proof.pdf) · [HTML](https://mnadomino.github.io/jacobi-hilbert-polya/paper/hilbert-polya-technical-proof.html) | The detailed proofs, arithmetic inputs and Lean dependency index in 251 pages. |
| [Interactive proof map](https://mnadomino.github.io/jacobi-hilbert-polya/proof-map.html) | Follow the arithmetic and operator arguments to their joint conclusion. Select a node for both manuscripts and the corresponding Lean source. |
| [Literature review](docs/literature-review.md) | How the construction relates to earlier theta quotients, spectral realizations and operator limits. |
| [Lean project](lean/) · [Main theorem](lean/OpenAIComparisonConcrete.lean) | The formal statement, its proof and the sources needed to build it. |
| [Kernel summary](docs/audit/kernel-summary.json) · [Proof graph](docs/audit/completed-proof.json) | The recorded dependency audit and its organization into proof milestones. |

To use the map offline, download the repository and open [`docs/index.html`](docs/index.html) in a browser. Keep the directory structure intact so the links into the papers work.

## Reading guide

### Short paper

| Section | Main question |
| --- | --- |
| 1. The construction and its scope | What does the operator recover, and where does arithmetic enter? |
| 2. The translation quotient | How do translates of a single kernel encode zeros and their orders? |
| 3. Normalized powers of compact operators | How does the positive limit turn generalized eigenvectors into the correct eigenspace dimensions? |
| 4. Finite arithmetic matrices | How do finite Euler approximations converge in trace norm, and in what order are the limits taken? |
| 5. The Weil trace and spectral identification | How does the arithmetic comparison identify the spectrum and yield the determinant and trace formulas? |

### Technical proof

1. **The Jacobi operator and its radial spectrum** develops the transform, translation quotient, resolvent and positive power limit. It specifies the signed operator’s domain and proves the finite approximation results.
2. **Prime excess and the arithmetic comparison** explains how a hypothetical off-line zero would force excess in a prime sum. The comparison bounds the same quantity, called gain, from above and constructs examples with arbitrarily large gain under that hypothesis. Read §§2.1–2.6 for the argument, then §§2.7–2.52 for the tensor, geometric and digit estimates it uses.
3. **The comparison and spectral identification** combines the resulting reality theorem with the radial spectrum. It identifies the eigenvalues with multiplicity and proves the determinant and trace identities.
4. **Appendix A** connects the mathematical steps to Lean declarations and records how the dependencies were checked.

## Run the Lean verification

Install Git and [Elan](https://github.com/leanprover/elan), the Lean toolchain manager. From the repository root, run these commands in a terminal or PowerShell.

```sh
cd lean
lake exe cache get
lake build OpenAIComparisonConcrete
```

Elan selects Lean 4.34.1 from [`lean-toolchain`](lean/lean-toolchain). The [Lake configuration](lean/lakefile.lean) and [manifest](lean/lake-manifest.json) pin Mathlib and its dependencies. The first run needs network access and can take substantial time. The cache supplies Mathlib artifacts. Lake then builds the project modules needed by the main theorem.

To see the theorem’s axiom report directly after the build, stay in `lean/` and run

```sh
lake env lean OpenAIComparisonConcrete.lean
```

Look for `HilbertPolya.OpenAIComparison.identification_from_upstream_comparison`. The recorded audit lists only `propext`, `Classical.choice` and `Quot.sound`. The theorem states four conclusions together — the full spectrum, eigenspace multiplicities, the Fredholm determinant and the arithmetic trace.

**Verification status.** On 22 December 2026 the packaged project built from source on Windows with Lean 4.34.1, local checkouts of the pinned dependencies and the Mathlib cache. The new export matched all 136,140 declarations and their dependency edges byte for byte. See the [build record](docs/audit/release-build.json) and [audit guide](lean/README.md). The check did not test a first-time network download or independently review the mathematics.

### Lean source guide

- [`Spectral/`](lean/Spectral/) contains the operator construction, approximation results and trace arguments.
- [`OAI/`](lean/OAI/) contains the upstream Lean modules used by the arithmetic comparison.
- [`OpenAIComparisonNoExcess.lean`](lean/OpenAIComparisonNoExcess.lean) and [`OpenAIComparisonIdentification.lean`](lean/OpenAIComparisonIdentification.lean) connect the arithmetic bounds to the operator theorem.
- [`OpenAIComparisonConcrete.lean`](lean/OpenAIComparisonConcrete.lean) supplies the four upstream inputs and proves the combined result.
- [`OpenAIIdentificationConstants.lean`](lean/OpenAIIdentificationConstants.lean) exports the declaration dependencies. See the [Lean guide](lean/README.md) for the optional audit.

## Check the release

From the repository root, run `python scripts/check_release.py` with Python 3.10 or later to check local links, proof references and dependency pins. The [GitHub workflow](.github/workflows/release-checks.yml) runs these checks on pushes to `main` and pull requests. It does not compile Lean. The [Lean guide](lean/README.md) explains how to reproduce and compare the kernel export separately.

## Attribution

The arithmetic comparison uses [OpenAI math at revision `0a7d702`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). Both manuscripts include references and an AI-assistance disclosure. See [NOTICES.md](NOTICES.md) for third-party licenses.

Original Lean code is under Apache 2.0, site code and release utilities under MIT, and original writing and illustrations under CC BY 4.0. See [licensing](LICENSE.md) for scope and exceptions.
