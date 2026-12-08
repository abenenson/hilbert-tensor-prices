# Hilbert-space tensor prices

[![Lean CI](https://github.com/abenenson/hilbert-tensor-prices/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/hilbert-tensor-prices/actions/workflows/lean.yml)

Theorem 1.1 of OpenAI's *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026) states that for every field and every real Hilbert space there exists **one compatible spectral price system** for all finite tensors over that field and all placements in that space. A binary wire costs the distance between its ends. A shared label of dimension $q$ costs the normalized Gaussian mean width of the occupied sites times $\log_2 q$. On each finite support of positive diameter, one spectral point evaluates every nonzero tensor, including tensors of different arities and placements with repeated or unused sites.

This project is independent of OpenAI. It formalizes the Hilbert-space limit in §6 and the deduction of Theorem 1.1. At OpenAI Math revision `3344da59991ed94f9ba711217b29c1d760badfa6`, the trust base includes the finite-dimensional flat law, homogenization, prime-field flats and their transfer to all fields, and the Haar concentration theorems `OAI.InvariantIsing.haar_lipschitz_upper_tail` and `OAI.InvariantIsing.haar_lipschitz_lower_tail`. The finite-comparison step of Theorem 6.1 uses Haar-random proper rotations where the paper uses Gaussian matrices, a Poincaré variance bound and the polar factor. [Preprint](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) · [Pinned Lean sources](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean)

```lean
import HilbertTensorPrices.AllFields

open HilbertTensorPrices OAI.LinearAlgebra.SpectralBooks

example (K Y : Type*) [Field K] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    ∃ Q : SpectralPlacementPrices K Y, HilbertPriceLaws Q :=
  exists_hilbert_prices
```

OpenAI Math proves the existence of prime-field flats and transfers them to every field in `OAI.Hierarchy.PrimeFlats` and `OAI.Hierarchy.PaperBounds`. The default import takes the flats as an explicit input.

## Theorems and conventions

The field and ambient space are universe-polymorphic. The finite tensor index type, each finite coordinate type and the common label type lie in `Type`. The ambient space may be incomplete. The real-valued API assigns price zero to the zero tensor. The paper uses minus infinity for its logarithmic price. The spectral evaluation formula below applies to nonzero tensors.

The following names are in `HilbertTensorPrices`. Fields of `HilbertPriceLaws` refer to the same witness supplied by `exists_hilbert_prices`.

| Paper clause | Lean declaration | What it gives |
| --- | --- | --- |
| 1.1, unconditional existence | `exists_hilbert_prices` | One system for the given field and real inner product space. |
| 1.1(1), wire | `HilbertPriceLaws.wire` | The binary price between two sites equals their distance. |
| 1.1(1), shared label | `HilbertPriceLaws.sharedLabel` | Any nonempty finite label set and any nonempty finite placement, including collisions. |
| Intrinsic normalization | `intrinsicMeanWidth_image_affineIsometry`, `placementWidth_pair` | The width agrees with upstream Gaussian mean width under finite-dimensional affine isometries. A pair has width equal to its length. |
| 1.1(2), spectral evaluation | `HilbertPriceLaws.spectrum` | One normalized spectral point for a finite injectively enumerated support of at least two sites. Its positive scale is the width of that support. |
| 1.1(2), compatibility | `HilbertPriceLaws.grouping`, `HilbertPriceLaws.enlargement` | Group along any map of indices. An empty fiber supplies the one-dimensional slot at an unused site. |
| 1.1(3) | `HilbertPriceLaws.congruent`, `HilbertPriceLaws.dilate` | Labeled distances determine prices. Nonnegative scaling multiplies every price by the same scalar. |
| 6.1, geometric laws | `Hilbert.exists_isometry_invariant_hilbert_prices` | Under finite-flat existence, a single system has congruent, translation-invariant, jointly convex and nonnegatively homogeneous prices. |
| Translation and convexity on the 1.1 witness | `HilbertPriceLaws.translate`, `HilbertPriceLaws.convex` | Both laws hold for each tensor on that system. |
| Zero convention | `HilbertPriceLaws.zeroTensor` | Every placement of a zero array has real price zero. |
| Bounded operators in §6 | `HilbertPriceLaws.operator_bound` | Applying $L$ to all leg positions gives price at most $\lVert L\rVert$ times the original price. |

`placementWidth` computes the width in the span of the displacements from a chosen occupied site. Its Gaussian has the standard law in that finite-dimensional space. For any spectral placement system **whose tensor prices are jointly convex**, `diagonal_eq_intrinsicMeanWidth` identifies the binary diagonal with this width. [Width definition and comparison](HilbertTensorPrices/IntrinsicWidth.lean) · [Diagonal theorem](HilbertTensorPrices/FlatWidth.lean)

## Imports

| Import | Entry point |
| --- | --- |
| `HilbertTensorPrices` | The full 1.1 conclusions from finite flats, the operator estimate and the recession interface. |
| `HilbertTensorPrices.IsometryInvariantHilbert` | Conditional Theorem 6.1. Supply spectral flats in each positive finite dimension. |
| `HilbertTensorPrices.AllFields` | `exists_hilbert_prices` constructs the witness over every field. |
| `HilbertTensorPrices.Conditional` | `exists_hilbert_prices_of_flats` gives every clause of 1.1 from those flats. |
| `HilbertTensorPrices.PlacementDilation` | `PlacementDilation.exists_placement_dilation_limit` gives an ordinary recession limit for convex prices with collapse and weighted transport. This module imports only Mathlib. |
| `HilbertTensorPrices.SpectralDilation` | `Spectral.Dilation.exists_homogenized_prices_of_convex` constructs one compatible recession system. `convexOn_of_dilation_limit` and `labeled_congruence_of_dilation_limit` transfer the indicated laws. |
| `HilbertTensorPrices.Examples.L2` | `Examples.exists_l2_showcase` constructs the system and all its example evaluations on ℓ². |
| `HilbertTensorPrices.Examples.L2Configuration` | `Examples.l2Showcase_of_laws` evaluates concrete arrays on square-summable sequences using a single witness of the laws. |

The recession interface generalizes the recession step of the paper’s lemma “Homogeneous flat prices” to real normed spaces. [Homogenization lemma](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex)

The ℓ² example uses three coordinate unit vectors. Four tensor legs occupy two of them. The example groups the coincident legs, adds the third slot, evaluates two nonzero arrays of different arities at one spectral point, and prices a ternary common label. It also checks wire length, congruence, translation, a midpoint inequality, dilation, the operator estimate and the zero tensor. [Configuration and evaluations](HilbertTensorPrices/Examples/L2Configuration.lean)

## Building

Use Python 3, Git and the Lean toolchain selected by `lean-toolchain`. A clean installation uses the following commands.

```sh
git clone https://github.com/abenenson/hilbert-tensor-prices.git
cd hilbert-tensor-prices
export LEAN_NUM_THREADS=2
python3 scripts/bootstrap.py
lake exe cache get
lake build
bash scripts/check.sh
```

The bootstrap uses exact Git revisions from the dependency locks. OpenAI Math checks eleven patched checkouts at specific paths inside its package directory and patches sixteen further dependencies. The script prepares these paths, verifies each patch and can be rerun. Lake may report that the patched dependency checkouts have local changes. Each module of this library compiles with warnings as errors. The pinned source for `OAI.LinearAlgebra.MatrixMultiplication.Model` emits an upstream linter warning at line 37 about `eval.match_1`. CI keeps that diagnostic visible. [Pinned package configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lakefile.lean) · [Audit script](scripts/Verify.lean)

The default target proves all clauses of Theorem 1.1 from finite-dimensional spectral flats. For Theorem 6.1 alone, build `HilbertTensorPrices.IsometryInvariantHilbert`, which imports 328 OpenAI Math modules.

| Build | Modules | Wall time on a Ryzen 9 9950X | Peak memory | Disk |
| --- | --- | --- | --- | --- |
| Default, with Mathlib already built | 610 OpenAI Math, 5 fixed-point-theorems | 2 min bootstrap + 17 min cold build and audit at 2 threads | 7 GiB per process | 15 GiB |
| All-fields upstream | 18,768 OpenAI Math, 37 lemmata, 5 fixed-point-theorems | About 9 h with some modules already built. 5 h 55 min at 8 jobs with 13,021 OpenAI Math modules already built. Slowest module 71 min. | 20–27 GB at 8 jobs, up to 10 GB per module | about 150 GiB (161 GB) |
| AllFields and ℓ² on a built upstream | 22 library modules for these two targets | About 1 min at 2 threads | 16 GiB per process | 141 MiB additional |

Hosted CI builds and audits the default library in a downstream Lake project on every push, and the release notes record the local audit of the all-fields target, whose upstream build exceeds the hosted runner time limit. [CI workflow](.github/workflows/lean.yml)

The one-minute library build had all 18,993 OpenAI Math modules already built and a warm filesystem cache. Disk figures exclude the toolchain and downloads. The wall time for an all-fields build from a truly empty machine is unmeasured.

### Building the all-fields theorem

Run the following in the root of a **bootstrapped clone of this library** with the matching Mathlib cache. Lake builds the upstream dependencies in place. The local check audits the upstream flats, both unconditional theorems and the library declarations, then checks the consumer. On a 32 GB machine set `LEAN_NUM_THREADS` to at most eight.

```sh
export LEAN_NUM_THREADS=8
lake build HilbertTensorPrices.AllFields HilbertTensorPrices.Examples.L2
bash scripts/check.sh --all-fields
```

In a downstream project with a Git dependency, run `bash .lake/packages/HilbertTensorPrices/scripts/check.sh --all-fields .` from the **consumer root**. The final dot selects the consumer’s prepared Lake workspace.

#### Optional reuse of a completed upstream build

In a separate OpenAI Math checkout at the pinned revision, run `lake update` from `lean/` to fetch the dependencies and apply the compatibility patches. [Upstream patch instructions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches/README.md)

From the destination library root, set `upstream` to that checkout’s `lean` directory and build the three seed targets once.

```sh
upstream=/absolute/path/to/math/lean
(cd "$upstream" && LEAN_NUM_THREADS=8 lake build OAI.Hierarchy.PrimeFlats OAI.Hierarchy.PaperBounds \
  OAI.Probability.InvariantIsing.Haar.HaarTwoSidedTail)
```

After the build finishes, these commands hardlink the three build directories into a freshly bootstrapped library clone on the same filesystem. Run them after preparing the matching Mathlib cache and before building the library. Keep the source build idle while reusing its artifacts.

```sh
packages=.lake/packages
mkdir -p "$packages/OAI/lean/.lake/build" "$packages/lemmata/lean/.lake/build" \
  "$packages/fixed-point-theorems/.lake/build"
cp -al "$upstream/.lake/build/." "$packages/OAI/lean/.lake/build/"
for dep in lemmata/lean fixed-point-theorems; do
  cp -al "$upstream/.lake/packages/$dep/.lake/build/." "$packages/$dep/.lake/build/"
done
lake build --no-build OAI.Hierarchy.PrimeFlats OAI.Hierarchy.PaperBounds \
  OAI.Probability.InvariantIsing.Haar.HaarTwoSidedTail
```

Once Lake reports that all three targets are up to date, run the all-fields build and check above in the destination library root.

### Using the library in another Lake project

Use the `v1.0.0` tag in the consuming project's `lakefile.lean` and in the checkout below, or use the same full commit hash in both places.

```lean
require HilbertTensorPrices from git
  "https://github.com/abenenson/hilbert-tensor-prices.git" @ "v1.0.0"
```

Prepare the package at that same revision before the first Lake command. Run these commands from the consuming project with the same `lean-toolchain`.

```sh
export LEAN_NUM_THREADS=2
mkdir -p .lake/packages
dependency=.lake/packages/HilbertTensorPrices
git clone https://github.com/abenenson/hilbert-tensor-prices.git "$dependency"
git -C "$dependency" checkout --detach v1.0.0
python3 "$dependency/scripts/bootstrap.py" --workspace .
lake exe cache get
lake build
```

For a path dependency, run the same bootstrap script from the checked-out library, again passing the consuming project as `--workspace`. The included standalone consumer uses this layout. [Lake configuration](examples/consumer/lakefile.toml) · [Consumer](examples/consumer/Consumer.lean)

Copyright 2026 Adam Benenson. Licensed under Apache-2.0. [License](LICENSE)
