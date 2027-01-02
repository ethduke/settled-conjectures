# Trotignon–Wang verification record

[Paper](https://www.alphaxiv.org/abs/2612.trotignon-wang-self-complementary-graphs) · [Public version checked](https://github.com/ethduke/settled-conjectures/tree/v1.9.0/trotignon-1308.6139) · [Current project](https://github.com/ethduke/settled-conjectures/tree/main/trotignon-1308.6139)

**Both independent checkers passed.** This review adapts the [MIT Langlands verification approach](https://math.mit.edu/~drew/gln/) to the graph proofs. Nanoda and con-leche checked the same 28,205 declarations. The [theorem list](roots.txt), [export record](export.log) and [validation summary](validated.txt) identify the scope and inputs.

## What the statements mean

The counts are isomorphism classes of graphs. Labels, a particular flip and a chosen partition do not enter the equivalence relation. Wang's condition is interpreted existentially. Some isomorphism from the graph to its complement must send the four nonempty parts to one another, possibly permuting their labels. The same partition need not work for every flip. For Trotignon the domain uses positive multiples of four. For Wang it uses even positive orders. See the public files Wang624.lean, GapAudit.lean and Audit.lean for these definitions and checks.

| Claim | Exported declarations |
|---|---|
| Trotignon, first order and uniqueness | Trotignon.unique_minimum |
| Wang, two distinct examples, minimum and enumeration | Wang.two_minimum624, Wang.exact_minimum624, Wang.enumerate624 |
| Common examples and exact orders | Orders.joint_all_orders, Trotignon.counterexample_order_iff, Wang.counterexample_order624_iff |
| Growth of the difference | Gap.cubic_bound, Growth.factorial_bound, Growth.explicit_bounds, Growth.log_gap_theta |
| Additional links to the counting definitions | PublicationAudit.T16, PublicationAudit.W16, PublicationAudit.excess16, PublicationAudit.common, PublicationAudit.published_bounds |

## Build provenance

On 2 January 2027 the Daytona worker retrieved the public v1.9.0 tag directly from GitHub. Its 65 Lean source hashes match SOURCES.sha256. The worker used Linux x86-64, eight CPUs and 32 GiB RAM. Lean 4.33.1 used cached Mathlib dependencies at 0df444a360eaa60ab8c11dca51a86af692955474. The project output directory started empty. No compiled Mac files were reused.

The first pass used six workers. WangFour0 exited with signal 9 and no Lean diagnostic. The cause was not established. The initial driver therefore reported only 61 completed modules. The sequential retry on the same worker compiled WangFour0, WangUpper, WangCount and Audit in dependency order. See [the initial build](build.log) and [the successful retry](resume.log) together. The retry used the same Lean flags and a fresh manifest check. All 65 modules passed. The 62 axiom reports in axioms.txt list only propext, Classical.choice and Quot.sound.

The exporter at 15f6055e299ad5b89345e533cc2192f4cc00f659 processed the Audit module with the 16 explicit roots listed in roots.txt. The [paper list](paper.txt) records all 11 names in the theorem table. The streamed name and axiom check is recorded in inspect.log. The raw export has SHA-256 ea9821e5160aec1bca572c12decaecf4c4521e7a1f7d5fd1ea58f7fcab415fd6.

## Independent checks

**Both external checkers accepted the same export.** The binaries were from Linux Lean 4.37.0. The [Nanoda](nano.start) and [con-leche](leche.start) start records include both binary hashes and the shared input digest. Each used two threads. Both started at 06:05:37 UTC on 2 January 2027 and ran concurrently on the same temporary Daytona worker.

| Checker | Finish UTC | Elapsed wall time | Result |
|---|---|---|---|
| Nanoda with strict axiom filtering | 06:25:01 | 19 min 24 s | Exit 0, silent success |
| con-leche in verified mode | 06:28:20 | 22 min 43 s | Exit 0, 28,205 declarations accepted |

The two start records identify the executable, command, configuration and input hashes. The done records contain the exit code and hashes of the raw output and unchanged input. Nanoda produced an empty log. The recorded hash is the digest of the empty file. The public audit modules supplied the statement checks.

Separate local computations reproduced the catalog of 443 classes and the tests of all 1,064 complementing permutations. The two graph drawings use the adjacency masks from the illustrated paper. The second graph has a skew partition. All 6,144 choices of four initial labels and a permutation of the labels were excluded as witnesses for Wang. See computations.log and examples.log.

The checks cover the formal statements under the stated interpretation. They do not confirm Wang's intended meaning or constitute human peer review. This is a public-source build with cached dependencies. No claim of network isolation or a separate comparator challenge is made.

## Reproduction

From this directory, run `sha256sum -c SHA256SUMS` and `python3 -IS validate.py` with Python 3.10 or later to recheck the saved records. This checks hashes and statuses without running either kernel. The bundle omits the large build directory and proof objects.

For a full replay on a Linux machine, obtain the public v1.9.0 source directory above, use Lean 4.33.1 on PATH, and set LEAN_PATH to the absolute search path for the indicated Mathlib checkout and its dependencies. Set EXPORTER to the pinned lean4export executable built for Lean 4.33.1 and CHECKER_BIN to the bin folder of Linux Lean 4.37.0. Install Python 3, zstd and coreutils. Then run

    bash rebuild.sh /absolute/path/to/trotignon-1308.6139

The reproduction driver uses one worker to keep memory down. It compares the rebuilt export to the recorded digest before running both checkers. Any mismatch requires investigation. The new combined driver is provided for convenience. This run used the separate build, retry, export and checker commands recorded above.

To repeat the computational review, run `bash review/replay.sh` in the source directory with NetworkX 3.5 and a C++17 compiler.
