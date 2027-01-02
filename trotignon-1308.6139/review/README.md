# Verification of the graph results in v1.9.0

A clean build on a temporary RunPod CPU worker compiled **65 of 65 modules** on 16 December 2026. Lean 4.33.1 used Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The build used cached third-party dependencies and no compiled project files. The 62 printed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

The [source manifest](SOURCES.sha256) identifies the exact inputs. [Module hashes](modules.csv) include the outputs from this Linux build. The [build log](build.log) contains interleaved progress lines from parallel jobs. See the [axiom reports](axioms.txt), [cross-check of the quotients](../Audit.lean) and [finite seed tests](../SeedAudit.lean).

The [independent kernel report](kernels/README.md) documents a later build and replay of the published theorem statements with Nanoda and con-leche.

## Reproduce

Run the first command from a Lake project using the pinned Mathlib version. The parallel builder uses up to nine processes. On a smaller machine, reduce both worker limits of 9 in [build.py](build.py). The second command needs Python 3.10+, NetworkX 3.5 and a C++17 compiler. Each script prints its temporary directory.

```bash
lake env bash /path/to/trotignon-1308.6139/check_all.sh
bash /path/to/trotignon-1308.6139/review/replay.sh
```

## What the review covered

Three AI reviewers from the same model family tested the work. No independent human peer review or confirmation of authorial intent is claimed.

- [Definition](reviewer_definition/REVIEW.md). Exhaustive tests of the illustrated graph and two 12-vertex examples explain why the existence of a suitable complementing permutation matters.
- [Classification](reviewer_class/REVIEW.md). A separate search covered 11 possible cycle types through order 16. It recovered 443 classes and checked all 1,064 isomorphisms to the complement across the catalog.
- [Growth](reviewer_growth/REPORT.md). The reviewer checked the induction, the possibility that partitions split groups and the loss of vertex labels. A pair of different matrices at order 28 gives isomorphic graphs, illustrating why the counting proof allows a factorial loss.

## Additional computations

[Direct cut and odd-hole enumeration](audit.py) and [coloring and clique calculations](reviewer_class/predicates.cpp) agree on the 399 Berge classes in the Wang catalog. All 442 classes other than index 48 admit a skew partition. Compare [cuts.csv](cuts.csv) and [profiles.csv](reviewer_class/profiles.csv) using the zero-based index in [wang16.csv](../wang16.csv). These two additional observations are computational. The existing exponential construction contains an induced seven-cycle, so an extension to Berge graphs needs a separate argument.
