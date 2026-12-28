# Details

This file gives the background, the method and the earlier work for each result in `README.md`.

## Review

AI tools (Claude and Codex) wrote the proofs. An independent AI referee compared eleven Lean statements with their
sources, line by line: Conjecture 4 of arXiv:2609.16843, Conjectures 3 and 4 of arXiv:2605.03691, both items of
arXiv:2602.17719, Conjecture 13 of arXiv:2509.19162, Conjectures 12, 13, 17 and 27 of arXiv:2603.22195 and
Conjecture 2 of OEIS A322069. All eleven passed. An independent AI referee also checked the general theorem in
`RepeatedLetters.lean`, the formula in `CosetWithoutInverses.lean`, Conjecture 24 in `Conjecture24.lean`, the
diameter in `DirectedThreeCycles01i.lean`, the refutation in `Conjecture26.lean` and the God's number in
`DirectedBinaryThreeCycles.lean`, the mode in `DirectedThreeCycles01iMode.lean` and the mode in
`AllThreeCyclesMode.lean`, the growth cells in `PrefixDownCyclesGrowth.lean`, the mean in
`DownCyclesInverseMean.lean` and the mean in `ZeroIJThreeCyclesMean.lean`, and passed all eleven. A different AI
model (GLM-5.4) was the referee for `CubicPancakeGirth.lean`. It compared the statements with quotations from
the paper and checked the method by hand, and it passed the file. It did not compile the file. An independent
AI referee checked `TrotignonSelfComplementary.lean`. At first it failed the file: the Lean statement allowed
k = 0, so the empty graph refuted it trivially. After the fix (k ≥ 1), it passed the file. An independent AI referee also checked `MostarOddRealizable.lean`
and passed it. An independent AI referee also checked `IntervalTransmissionIrregular.lean` and passed it. An
independent AI referee also checked `ExplicitDiameters.lean` (Smolensky) and passed it after corrections to the
comments. A separate Codex referee checked `MostarBipartite.lean` against the source extracts
and passed it. Its independent calculation found no index 13 among 4,251 connected candidates
before the special labelling of the 11-vertex case. It also checked all seven small witnesses and
both infinite families through t = 64.

Two Codex referees each checked one OEIS statement against its source and recompiled the proof
in the pinned Lean environment. Both proofs passed.

- For `A403472.lean`, the referee checked the real cube root, the normalization and the limiting
  constant against OEIS revision 12. An independent expansion by the generalized binomial theorem
  over the rationals reproduced all 18 published coefficients.
- For `A001840.lean`, the referee checked the generating function, index zero and the integer floor
  against OEIS revision 258. Multiplication of geometric series and rational bounds on the exponential
  reproduced all 1,001 terms in the [OEIS term file](https://oeis.org/A001840/b001840.txt).

Human review remains outstanding. If you find a problem, please open an issue.

## The 3-sumfree sequences S(1, d−1, 2d−1)

A greedy, strict 3-sumfree sequence starts with three numbers. Each next entry is the smallest number above the
last entry that is not a sum of three different earlier entries. Conjecture 4 of arXiv:2609.16843 says that
S(1, d−1, 2d−1) is ultimately periodic for every d ≥ 3. It also says that the preperiod is d + 3, the period
is d and the modulus is 8d − 1, except for d = 3 and d = 5.

The conjecture is false as printed. For d = 4 the period is 3 and the modulus is 27
(`Conjecture4Disproof.lean`). For d ≥ 6 the preperiod is d + 3, the period is d and the modulus is 8d − 3
(`Conjecture4Family.lean`). For d = 3, 4 and 5 the values are (5, 1, 5), (7, 3, 27) and (13, 10, 104)
(`Conjecture4Small.lean`). Thus the periodicity part of the conjecture is true for every d ≥ 3.

## Queneau's periods

A 0-additive sequence with base {a, b} is the greedy, strict 2-sumfree sequence that starts with a and b. Its
period is the smallest period of its first differences. Queneau gave formulas for this period for the bases
{1, k} and {2, k}. Van Berkel and Bosma include these formulas in Conjecture 5 of arXiv:2609.18522. They
checked them by computer for d ≤ 500.

The files `Base1.lean` and `Base2.lean` prove both formulas for every k. Each proof gives an explicit
description of the sequence: a finite start and a set of residues modulo a modulus that is linear in k.
`STRUCTURE.md` lists these descriptions for the base {2, k}. Conjecture 5 for f ≥ 3 is still open.

## Unimodular zerofree matrices

An integer matrix M is unimodular if its determinant is 1 or −1. M is zerofree if M and M⁻¹ have no zero entry.
Let α and β be the largest absolute entries of M and M⁻¹. Finch states four conjectures about small values of
α and β in arXiv:2605.03691.

Conjectures 1, 2 and 3 are true. A finite search with a symmetry reduction proves Conjectures 1 and 2. A short
argument modulo 3 proves Conjecture 3 (`Conjecture3.lean`). Conjecture 4 is false: a 6 × 6 unimodular zerofree
matrix with α = β = 3 exists. `Conjecture4.lean` contains this matrix and its inverse.

## Minimal 6 × 6 and 10 × 10 matrices

In arXiv:2602.17719, a unimodular zerofree matrix is minimal if the largest absolute entry of (M M⁻¹) is as
small as possible. Finch lists 203 classes of minimal 6 × 6 matrices and conjectures that the list is complete.
The list is not complete. The matrix C + 2I is a 204th class, where C is the conference matrix of order 6. This
matrix has 6 entries of absolute value 2. Each listed class has 9 or more such entries, and this number does not
change under the equivalence (`List203.lean`).

Finch also writes that the 10 × 10 case remains open. `TenByTen.lean` shows that the minimum is 2. The lower
bound is Proposition 0 of arXiv:2605.03691, a parity argument. An explicit 10 × 10 matrix gives the upper bound.

## Reversals and transposons on binary cosets

Conjecture 13 of arXiv:2509.19162 is about binary words of length n with ⌊n/2⌋ zeros. The start is the sorted
word 0…01…1. A move is a reversal of a segment, or a transposon, which cuts a segment out and puts it back at a
different position. The conjecture has nine parts about the number of words at each distance from the start.

`Conjecture13.lean` proves all nine parts for both kinds of move. The key fact is that the distance of a word is
its number of adjacent pairs 1, 0. Thus the growth is C(m, k)² for n = 2m and C(m, k)·C(m + 1, k) for
n = 2m + 1, and God's number is ⌊n/2⌋. The file also gives the exact mean, skewness and excess kurtosis, and the
longest words. Part 9 shows that the normalized distance converges in distribution to the standard Gaussian.

Part 4 needs a correction. The value ⌊(n+1)/4⌋ is always a mode. If n mod 4 = 2, the next value is a second
mode. The other parts are true as stated.

## Directed 3-cycles (0 1 i)

Table 4 of arXiv:2509.19162 lists the Cayley digraph of the alternating group A_n with the generators (0 1 i),
i = 2, …, n − 1, without inverses (the CayleyPy function `three_cycles_01i` with `add_inverses=False`). The table
gives the diameter (3n − 5)/2 + (iⁿ + (−i)ⁿ)/4 and marks it as a conjecture of the CayleyPy project. This value is
(3n − 4)/2 for n ≡ 0 mod 4, (3n − 6)/2 for n ≡ 2 mod 4 and (3n − 5)/2 for odd n.

`DirectedThreeCycles01i.lean` proves this value for every n ≥ 3. Theorem `conjecture` uses the three cases,
theorem `conjecture_formula` uses the printed form, and theorem `conjecture_pairs` gives the same value for the
diameter over all ordered pairs of vertices. The proof gives an exact distance formula for every even permutation
(theorem `dist_eq_F`). Look at the cycles of the permutation σ, read as the map j ↦ σ(j). Each cycle of length
l ≥ 2 that contains neither 0 nor 1 has weight l + 1. If 0 and 1 are in different cycles, let a and b be the
numbers of other points in the cycles of 0 and of 1. The distance is a + b plus the weights, plus 1 unless the
weights split into two groups with a + (first group) = b + (second group). If 0 and 1 are in the same cycle, let α
be the number of points strictly between 0 and 1 when following σ from 0, and β the number strictly between 1 and
0 when following σ from 1. The distance is α + β + 1 plus the weights, minus 1 if the weights split into two groups
with β + (first group) = α + 1 + (second group). One move changes this value by at most 1, and a rule selects a
move that lowers it by exactly 1.

Prior work. This digraph is the uni-directional alternating group graph UAG_n of Jwo and Tuan
([J. Inf. Sci. Eng. 15 (1999) 419–427](https://doi.org/10.6688/JISE.1999.15.3.6)), defined there with the
generators (1 2 i), 3 ≤ i ≤ n. It was introduced by Chern, Tuan and Jwo
([COCOON 1995](https://doi.org/10.1007/BFb0030870)); we have seen only the abstract of that paper. Lemma 7 of
the 1999 paper states the diameter, obtained from the worst case of a routing algorithm. Its value agrees with
the formula above when n is not 3 mod 4. For n ≡ 3 mod 4 it gives (3n − 7)/2, which is 1 less than the true
value: for n = 3 it gives 1, while the digraph is a directed triangle with diameter 2. The 1999 paper also uses
the weights l + 1 and the balanced split. Its case analysis says, with informal arguments, which of two
consecutive values occurs, except when (in its numbering) 1 and 2 lie in different nontrivial cycles, a case it
leaves to the reader; its Theorem 6 states each distance only as one of two consecutive values. Thus the method
is not new. The new parts are a complete proof of the exact distance in every case and of the diameter for
every n, and the correction for n ≡ 3 mod 4. We could not read the full text of the 1995 paper, or of Cheng and
Lipman ([Networks 35 (2000) 139–144](https://doi.org/10.1002/%28SICI%291097-0037%28200003%2935:2%3C139::AID-NET4%3E3.0.CO;2-E)),
who study an orientation of the alternating group graph. We found no complete proof of this diameter in other
sources. The inverse-closed row (01i)I, with diameter ⌊3(n − 2)/2⌋, is the alternating group graph of Jwo,
Lakshmivarahan and Dhall ([Networks 23 (1993) 315–326](https://doi.org/10.1002/net.3230230414)).

### Mode column

Table 4 also gives the mode of the growth of this digraph, that is the most frequent distance from the
identity, as n − 1. It marks this value as a conjecture of the CayleyPy project. The paper fits such values
on its data for small n (Cayley graphs up to n = 15). It gives them as conjectures for large n.
`DirectedThreeCycles01iMode.lean` shows that the value is not correct for n = 29. In A_29, the number of
vertices at distance 28 = n − 1 from the identity is 1178261929523287556251595867655 (theorem
`growth_29_28`). The number at distance 29 is 1179481813650500948509671836100 (theorem `growth_29_29`), which
is larger (theorem `growth_lt`). Theorem `mode_refuted` states that distance n − 1 is not a most frequent
distance for n = 29. The proof uses the exact distance formula `dist_eq_F` of `DirectedThreeCycles01i.lean`
and counts the permutations with given cycle data. Theorem `growth_eq` gives each layer size as a computable
sum for every n ≥ 2. The Lean kernel evaluates the two sums for n = 29 (`decide +kernel`).

A separate computation (not in Lean) gives more data. The mode is n − 1 for 5 ≤ n ≤ 28, which agrees with the
data of the paper. The mode is n for 29 ≤ n ≤ 40. The Lean file proves the failure only for n = 29. It does not
prove that n − 1 is not the mode for all large n. We found no earlier statement that this value fails, and no
table of layer sizes for this digraph.

## Directed 3-cycles on binary words

Table 5 of arXiv:2509.19162 lists the Schreier graph of binary words with ⌊n/2⌋ zeros, where the generators are
the CayleyPy cycles (i, i+1, i+2) without inverses. Each move rotates three adjacent letters one place to the left.
The start word is 0…01…1. The table gives God's number n²/8 + I(%4) and marks it as a conjecture. The legend says
that I is "some quasi-polynomial typically of zero degree". The same graph, with l zeros and m ones, is the k = 3
case of Conjecture 13 and the k = 3 clause of Conjecture 15 of arXiv:2603.22195.

`DirectedBinaryThreeCycles.lean` proves the exact distance from the start word 0^l 1^m to every word (theorem
`dist_eq`). Let D_j be the position of the j-th zero minus j. The distance is the sum of ⌈D_j/2⌉, plus 1 when D_0
is odd and (l = 1 or D_1 is even). The only exception is l = m = 1, where the word 10 cannot be reached. The file
also proves that the largest distance from the start word is l⌈m/2⌉ + [m even] for l ≥ 2 (`ecc_eq`). For
l = ⌊n/2⌋ and every n ≥ 3, God's number is (n² + 8)/8, (n − 1)(n + 3)/8, n(n + 2)/8 and (n² + 7)/8 for
n ≡ 0, 1, 2, 3 (mod 4) (`godNumber_eq`, `eight_mul_godNumber`). Thus the table value n²/8 + I(%4) is correct, with
I(n) = 1, (2n − 3)/8, n/4 and 7/8. This I has degree one for n ≡ 1, 2 (mod 4).

The k = 3 case of Conjecture 13 of arXiv:2603.22195 is true for all n ≥ 3 (`conj13_k3`; the paper says from
n = 4). The k = 3 clause of its Conjecture 15 is true for l ≥ 3, n ≥ l + 1, and for l = 2 (`conj15_k3`,
`conj15_k3_two`). Both conjectures are false as wholes: Conjecture 13 at k = 2 (`Conjecture13.lean`) and
Conjecture 15 at k = 5 ([trureturing](https://github.com/the-omega-institute/trureturing)). Here the diameter is
the largest distance from the start word, as CayleyPy calculates it and as the generating function of the paper
shows. The largest distance between two words can be larger (10 against 9 at n = 8 and l = 4, by breadth-first
search). The file also proves the same results for the distance to the start word (`distTo_eq`, `eccTo_eq`).
The inverse-closed version of this graph is the k = 3 part of Conjecture 16, which trureturing proves
([PR 10248](https://github.com/the-omega-institute/trureturing/pull/10248)).

## All 3-cycles

Table 4 of arXiv:2509.19162 lists the Cayley graph of the alternating group A_n with all 3-cycles as
generators (the CayleyPy function `three_cycles`, which contains both orientations of each 3-cycle). The
Diameter column gives D = ⌊n/2⌋. The Mode column gives D − 0|1 and marks it as a conjecture of the CayleyPy
project. By the legend of the table, a|b means a for even n and b for odd n. Read this way, the most frequent
distance from the identity is D for even n and D − 1 for odd n.

The distance of an even permutation σ from the identity is (n − c)/2, where c is the number of cycles of odd
length of σ, fixed points included. This is a classical result of Herzog and Reid
([J. Austral. Math. Soc. Ser. A 22 (1976) 321–331](https://doi.org/10.1017/S1446788700014774)); see also
Proposition 3.1 of Mühle and Nadeau ([Algebraic Combinatorics 2 (2019) 1285–1310](https://doi.org/10.5802/alco.83)).
`AllThreeCyclesMode.lean` proves it again (theorem `dist_eq_cOdd`), and proves the diameter ⌊n/2⌋ for n ≥ 3
(theorem `diam_eq`). Each layer is then a sum over cycle types (theorem `growth_eq_layer`), which the Lean
kernel evaluates (`decide +kernel`).

As printed, the entry is false. A_4 has 1, 8 and 3 vertices at distances 0, 1 and 2 (theorem `growth_4`), so
the most frequent distance is 1, not D = 2 (theorem `printed_fails_4`). A separate computation (not in Lean)
shows that the printed order fails at every n from 3 to 26, which includes all the data of the paper
(n ≤ 15). The swapped order (D − 1 for even n, D for odd n) fits every n from 3 to 26. The Mean entry
≈ D − 0.5|1 of the same row also fits only in the swapped order, and the row LX-Glushkov also puts odd n
first. So the row probably means the swapped order. The swapped order is false too. In A_27, the number of
vertices at distance 12 is 2467655415831905227698575625 (theorem `growth_27_12`), and the number at distance
13 = D is 2410306187667294268195593750 (theorem `growth_27_13`), which is smaller (theorem
`swapped_fails_27`). Theorem `both_readings_refuted` states both results.

The Lean file proves the failures only for n = 4 and n = 27. It does not prove that the entry fails for all
large n. A separate computation (not in Lean) gives the most frequent distance for every n ≤ 600. For odd n it
is D up to n = 25 and D − 1 from n = 27 to 599. For even n it is D − 1 from n = 4 to 236 and D − 2 from
n = 238 to 600. So even the weaker claim "D or D − 1" fails at n = 238; the Lean file does not prove this. We
found no earlier statement that this entry fails, and no table of these layer sizes in the OEIS.

The cycle data, the move table of the 3-cycles (0 1 x) and the count of permutations by cycle type are copied
with their proofs from `DirectedThreeCycles01i.lean` and `DirectedThreeCycles01iMode.lean` in this folder
(about 1,700 of the 2,351 lines). The new parts are the distance for all 3-cycles, the layer sum, the diameter
and the two refutations.

## Prefix cycles and down cycles

Table 4 of arXiv:2509.19162 lists two Cayley digraphs of S_n without inverses. Pref.cyc uses the prefix cycles
(0 1 … j−1), j = 2, …, n (the CayleyPy function `prefix_cycles`). Down.cyc uses the cycles (i i+1 … j),
0 ≤ i < j < n (`down_cycles`). The table gives statistics of the growth, that is of the distance from the
identity of a random permutation. It marks the following values as conjectures of the CayleyPy project:

* For Pref.cyc, skewness → −1.25 and kurtosis → 1.55.
* For Down.cyc, mean ≈ 0.86n.

The paper obtains such values as fits for small n and gives them as conjectures for large n. Its kurtosis is
the excess kurtosis (0 for a Gaussian law).

A Pref.cyc generator moves the first entry to a later position: it is a top-to-random move (Aldous and
Diaconis 1986). `PrefixDownCyclesGrowth.lean` proves the following for Pref.cyc:

* The distance of w is n − ℓ(w), where ℓ(w) is the largest l such that the values n−l, …, n−1 appear in
  increasing order (theorem `pref_dist`).
* There are n!/(n−d)! − n!/(n−d+1)! permutations at distance d, for 1 ≤ d < n (`pref_growth`; OEIS A130477).
* The skewness is at most −1.268 and the excess kurtosis at least 1.669 for every n ≥ 7
  (`pref_skewness_le`, `pref_kurtosis_ge`). Hence neither tends to the printed value
  (`pref_skewness_not_tendsto`, `pref_kurtosis_not_tendsto`).

A separate computation (not in Lean) gives the limits. They are −1.2720 for the skewness and 1.7054 for the
kurtosis, in closed form −(2e³ − 9e² + 10e)/(e(3−e))^{3/2} and (37e − 40e² + 18e³ − 3e⁴)/(e(3−e))² − 3. The
printed values are close to the values at n = 6 (−1.2534 and 1.5436). For the skewness the difference is
only in the second decimal. For the kurtosis it is 0.15.

For Down.cyc the file proves the following:

* The distance of w is n minus the number of left-to-right maxima of w (`down_dist`).
* The layer d has c(n, n−d) elements, an unsigned Stirling number of the first kind (`down_growth`). This
  proves the paper's "Stirling" entry.
* The mean is exactly n − H_n (`down_mean`). So Mean/n → 1 (`down_mean_div_tendsto`), and 0.86 is not the
  leading coefficient (`down_mean_not_tendsto`).

The value 0.86 matches the slope of a straight line fitted to n ≤ 13. The true slope 1 − 1/(n+1) tends to 1.
The record counts and their mean H_n are classical (Rényi 1962; Knuth, TAOCP Vol. 1, §1.2.10).

The file also proves these entries of the two rows: the diameter n − 1 of both digraphs (`pref_diameter`,
`down_diameter`), the mode n − 1 of Pref.cyc for n ≥ 3 (`pref_mode`), and the exact Pref.cyc mean
n − Σ_{l=1}^{n} 1/l!, printed as n − 1.7 (`pref_mean`). We found no earlier statement that these entries
fail.

## Down cycles with inverses

Table 4 of arXiv:2509.19162 also lists the Cayley graph of S_n that the cycles (i i+1 … j), 0 ≤ i < j < n,
and their inverses generate. This is row Down.cyc+I: the CayleyPy function `down_cycles` with inverses added.
Its Mean cell is ≈ 0.75n. The table marks this value as a conjecture of the CayleyPy project. The paper obtains
such values as fits for small n and gives them as conjectures for the leading term at large n.

One generator moves one entry of the array to a different position. So the distance of w from the identity is
n − LIS(w), where LIS(w) is the length of a longest increasing subsequence of w. This is Ulam's metric (Ulam
1972; see [Aldous and Diaconis 1999](https://doi.org/10.1090/S0273-0979-99-00796-X)).
`DownCyclesInverseMean.lean` proves the following:

* The distance of w is n − LIS(w) (theorem `downI_dist`). The layer d is the set of permutations with
  LIS = n − d (`downI_growth`). The diameter is n − 1 (`downI_diameter`), as the row says.
* The mean of LIS over all n! permutations is at most 6⌊√n⌋ + 7 (`expected_lis_le`). This is a first-moment
  bound. The argument goes back to Hammersley (1972).
* Hence n − 6⌊√n⌋ − 7 ≤ Mean ≤ n (`downI_mean_ge`, `downI_mean_le`), and Mean/n ≥ 0.9 for every n ≥ 10000
  (`downI_mean_div_ge`). So Mean/n → 1 (`downI_mean_div_tendsto`), and Mean/n does not tend to 0.75
  (`downI_mean_not_tendsto`).

By Logan and Shepp (1977) and Vershik and Kerov (1977), the mean of LIS is asymptotic to 2√n. So the mean
distance is n − 2√n + o(√n). [Baik, Deift and Johansson (1999)](https://arxiv.org/abs/math/9810105) give the
next term, of order n^{1/6}. This file does not prove these asymptotics. A Lean proof that the mean of LIS is
asymptotic to 2√n is in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
(`Equiv.Perm.vershikKerov_uniformExpectedLis_tendsto`). The bound in this file is a short self-contained one.

A separate computation (not in Lean) gives the exact mean n − E[LIS]. Mean/n is 0.567 at n = 10 and 0.629 at
n = 15. It reaches 0.75 first at n = 40. The increments of the mean are 0.72 to 0.77 for n = 10 to 15. So 0.75
matches the slope of the data for small n. It is not the leading coefficient, which is 1. We found no earlier
statement that this entry fails.

## 3-cycles through 0

Table 4 of arXiv:2509.19162 has a row (0ij). This is the Cayley graph of A_n that all 3-cycles (0 i j)
generate (the CayleyPy function `three_cycles_0ij`; its docstring says S_n, but the graph has n!/2 vertices).
In the literature this graph is the extended alternating group graph EAG_n
([Huang and Huang 2019](https://arxiv.org/abs/1711.08944)). Its Mean cell is ≈ 0.55n. The table marks this
value as a conjecture of the CayleyPy project. The paper obtains such values as fits for small n and gives them
as conjectures for the leading term at large n.

`ZeroIJThreeCyclesMean.lean` proves the following:

* Exactly the even permutations are reached (`reach_iff`), and the mean is the sum of their distances divided
  by n!/2 (`mean_eq`).
* For an even w with m moved points and c nontrivial cycles, 2·dist(w) ≤ m + c − 2[w(0) ≠ 0]
  (`zeroij_dist_le`), and 2·dist(w) is at least the number of moved points other than 0 (`zeroij_dist_ge`).
* The total number of cycles of all permutations of n points is n!·H_n (`sum_cyc`).
* Hence (n − 1)/2 − H_n ≤ Mean ≤ n/2 − 1 + H_n for every n ≥ 2 (`zeroij_mean_ge`, `zeroij_mean_le`), and
  Mean/n ≤ 0.54 for every n ≥ 130 (`zeroij_mean_div_le`). So Mean/n → 1/2 (`zeroij_mean_div_tendsto`), and
  Mean/n does not tend to 0.55 (`zeroij_mean_not_tendsto`).

So 0.55 is not the leading coefficient. The difference is small (0.50 against 0.55). The value 0.55 is a fair
slope for small n: the mean grows by 0.48 to 0.59 for each step from n = 4 to n = 10. We claim nothing about
the cell as a fit for small n, and nothing about the other cells of the row.

The true leading term n/2 is not new. A 3-cycle (0 i j) is a product of two transpositions (0 i), so the
distance is half the distance in the star graph of Akers, Harel and Krishnamurthy (1987) and Akers and
Krishnamurthy (IEEE Trans. Comput. 38 (1989), 555–566). The average distance of the star graph is
n + H_n − 4 + 2/n. Only the comparison with the printed cell is new. We found no earlier statement that this
entry fails.

A separate computation (not in Lean) gives the exact distance (m + c − 2[w(0) ≠ 0])/2 for n ≤ 10, and the
exact mean (n + H_n − 4 + 2/n)/2 + (−1)^n/(2n(n − 1)) for n ≤ 400. With this formula, Mean/n is largest at
n = 78, where it is 0.5062.

## Consecutive cycles in CayleyPy-4

arXiv:2603.22195 states many conjectures about graphs that consecutive k-cycles generate on S_n and on its
cosets. Three of these conjectures are false as printed. Conjecture 17 is true.

Conjecture 12 is about the Cayley graph of S_n with the consecutive k-cycles and their inverses. Item 4 says that
the last layer contains the reversal R or a permutation R' = R ∘ (i, i+1). Item 5 says that the choice between R
and R' has period k − 1. For k = 3 the two items cannot both be true. All 3-cycles are even, thus the graph
contains only even permutations. R is even exactly when n mod 4 is 0 or 1, and R' has the opposite sign. Thus the
period is 4, not 2 (`Conjecture12.lean`). This is a real error. The intended period is possibly 2(k − 1).

Conjecture 13 gives a formula for the diameter of the binary coset graph without inverses. The paper says that
the formula is correct for all values of k when n is sufficiently large. For k = 2 the formula gives
⌊n/2⌋·⌈n/2⌉ + 1 for every n. The true diameter is ⌊n/2⌋·⌈n/2⌉, because each word is at most its number of
inversions away from the start word (`Conjecture13.lean`). The paper gives this k = 2 value in the same
subsection, thus the error is only in the boundary case k = 2.

Conjecture 27 gives the eccentricity of the word 0101… in the coset graphs of wrapped cycles. Clause (b) says
that for k = 3 the graphs with and without inverses have the same eccentricity from n = 9. At n = 9 the graph
without inverses has eccentricity 5, but the formula gives 4. Clause (d) is for k = 4 from n = 7. At n = 8 the
formula gives 1, but the true eccentricity is 3 (`Conjecture27.lean`). These failures are probably misprints in
the start values. In our computations the two clauses are correct for 10 ≤ n ≤ 24 and 12 ≤ n ≤ 24.

## Conjecture 17 of CayleyPy-4

Conjecture 17 of arXiv:2603.22195 is about words that contain the letters 0, 1, …, n − D − 1 once each and D
copies of one larger letter. A move rotates three adjacent letters to the left or to the right. The conjecture
gives the largest distance from the sorted word for D = 4 and for D = 3. For D = 4 the value is (n² − n − 12)/4
or (n² − n − 10)/4, and for D = 3 it is (n² − n − 4)/4 or (n² − n − 6)/4, as n mod 4 is 0, 1 or 2, 3.

`Conjecture17.lean` proves the conjecture. It also proves a more general result: for every D ≥ 2 and n ≥ D,
the largest distance is ⌈M/2⌉, where M = C(n, 2) − C(D, 2) is the largest number of inversions. The lower
bound is true because one move changes the number of inversions by at most 2. For the upper bound, the proof
moves the letters 0, 1, 2, … to the front, two places per move. When a letter must also move one single place,
the same move shifts the next letter one place to the left. The proof counts the moves in blocks of four
letters. For each block the budget is an even number, and the proof saves the one move that the block needs.

Notes on the statement. The paper gives the D = 3 formulas from n = 2, but there the formula gives −1 and no
such word exists, so the file states them from n = 3. The distance is measured from the sorted start word, as in
the breadth-first search of CayleyPy. For D = 2 the file gives ⌊n(n − 1)/4⌋. The words with D = 2 correspond to
the alternating group A_n, thus this value is the diameter in the k = 3 Cayley theorem of the paper; the file
does not formalize this correspondence. The CayleyPy authors already mark this value as proved
([arXiv:2509.19162](https://arxiv.org/abs/2509.19162), Table 4).

Related work. Heath and Vergara use the same insertion method for short block-moves, which also allow adjacent
swaps ([Algorithmica 28 (2000)](https://doi.org/10.1007/s004530010041)). The project
[trureturing](https://github.com/the-omega-institute/trureturing/blob/main/D5/S3/Combinatorics/ShrunkenGrassmannianThreeCycleDiameter.lean)
proves the k = 3 clause of Conjecture 16 of the same paper, for binary words.

## Words with repeated letters

This section is about a new theorem that extends Conjecture 17 of CayleyPy-4. Take a word with n letters in
which at least one letter occurs two or more times. Let M be the number of position pairs that hold different
letters. If letter x occurs m_x times, then M = C(n, 2) − Σ C(m_x, 2), and M is the largest possible number of
inversions. A move rotates three adjacent letters to the left or to the right.

`RepeatedLetters.lean` proves that the largest distance from the sorted word to a rearrangement of the word is
⌈M/2⌉ (theorem `ecc_eq`). The lower bound is true because one move changes the number of inversions by at most 2.
For the upper bound (theorem `upperBoundAll`), the proof uses a fixed rule. While the largest letter occurs only
once, the rule moves it to the right end. After that, the rule moves the leftmost smallest letter to the front.
A letter moves two places per move. When a letter must move an odd distance, one move moves it one place and
swaps two other adjacent letters, and the proof selects this pair. Sometimes a step costs one move more than the
budget gives. Then the swap puts the remaining word into a class where ⌈M/2⌉ − 1 moves are sufficient. These
classes use the smallest letter that has an odd number of larger letters. One induction on the length proves both
bounds together.

Prior work. Some special cases have proofs already. `Conjecture17.lean` above covers words where only one letter
repeats and all other letters occur once. This includes the alternating group A_n, where one letter occurs two
times. The project
[trureturing](https://github.com/the-omega-institute/trureturing/blob/main/D5/S3/Combinatorics/ShrunkenGrassmannianThreeCycleDiameter.lean)
proves the case of binary words (the k = 3 clause of Conjecture 16 of arXiv:2603.22195). For permutations,
when adjacent swaps are also moves (short block-moves), Heath and Vergara prove that the largest distance is
⌈C(n, 2)/2⌉ ([Vergara, thesis, 1997, Theorem 6.17](https://vtechworks.lib.vt.edu/items/d72c5306-af41-4e38-af98-fcf5d0dfd52d);
[Algorithmica 28 (2000)](https://doi.org/10.1007/s004530010041)). Their proof uses the same lower bound and a
similar insertion method, but with adjacent swaps the parity problem does not occur. Thus the new part of this
theorem is the types with at least three different letters where two or more letters repeat, or where one
letter repeats at least three times and is neither the smallest nor the largest letter (for example
0 1 1 1 2). The other types follow from the earlier results, for some types with the symmetry that reverses
the word and the order of the letters. We did not find the new part in the literature, in the CayleyPy
papers and the papers that cite them, in the OEIS, or in public solver repositories. We could not read
two possibly related sources: a 1998 paper by Heath and Vergara in
[Discrete Applied Mathematics 88](https://www.sciencedirect.com/science/article/pii/S0166218X98000729) (access
refused), and the paper On sorting by 3-bounded transpositions
([link](https://publications.iitm.ac.in/pdf/publisher-pdf-fulltext-on-sorting-by-3-bounded-transpositions-2);
the server did not answer).

Notes on the statement. The file measures the distance from the sorted word, as the breadth-first search of
CayleyPy does. The file does not give the distance between two arbitrary words.

## 3-cycles without inverses

A table of arXiv:2603.22195 (section Not inverse closed case) gives God's numbers for words that contain the
letters 0, 1, …, n − D − 1 once each and D copies of the letter n − D. A move rotates three adjacent letters
in one direction only, as the CayleyPy generators (i, i+1, i+2) without inverses do. God's number is the largest
distance from the start word 0 1 … (n − D − 1) followed by the D equal letters. The paper prints the values for
n ≤ 14 and does not give a formula.

`CosetWithoutInverses.lean` proves that for 2 ≤ D ≤ n − 1 God's number is ⌊n²/4⌋ − ⌊D²/4⌋ + 1 (theorem
`godNumber_eq`). An independent referee computed all 48 printed values for k = 3 and D ≥ 2 again, and all agree.
The lower bound uses a potential: for each letter x, let r_x be the number of larger letters before x. The sum of
⌈r_x/2⌉, plus 1 when the number of inversions is odd, decreases by at most 1 in each move. Three explicit words
reach the bound. For the upper bound, the proof moves the smallest letter to the front. A letter moves two places
per move; an odd distance costs one extra move, and this move also swaps two other adjacent letters, which the
proof selects. When a step costs more than the budget gives, the selected swap makes the next step or the step
after it save the move again. One induction on the length proves the bound.

Scope and prior work. For D = 1 (the column without equal letters) the value is ⌊n²/4⌋, one less than the formula.
For D = 2 the graph is isomorphic to the Cayley graph of A_n with the same generators, so that column is also
⌊n²/4⌋. [arXiv:2509.19162](https://arxiv.org/abs/2509.19162) (Table 4) gives this value as a conjecture, and the
repository [cayley-adj3](https://github.com/logical-intelligence/cayley-adj3) proves it in Lean. Thus the new part
is 3 ≤ D ≤ n − 1. The file proves all cases 2 ≤ D ≤ n − 1 with the standard axioms only.

## Conjecture 24 of CayleyPy-4

Conjecture 24 of arXiv:2603.22195 is about binary words on a circle. A word has l zeros and n − l ones. A move
rotates the three letters at the positions i, i + 1 and i + 2 (mod n) to the left or to the right. These moves are
the CayleyPy generators `wrapped_k_cycles(n, 3)` with their inverses. The conjecture gives the diameter
⌈l(n − l)/4⌉ + [n ≡ 0 mod 4 and l ≡ 2 mod 4].

`Conjecture24.lean` proves this value for every n ≥ 4 and every l from 0 to n. Theorem `conjecture24` gives the
largest distance from the start word 0^l 1^(n−l). This is the value that CayleyPy calculates. Theorem `diam_eq`
gives the same value for the largest distance between two words.

On binary words, a move swaps two different letters at distance 1 or 2 on the circle. The lower bound counts the
zeros in each half of the circle. In one move, the sum of the differences from the start word changes by at most 4.
The start word turned by half a turn has a sum of l(n − l) or more. When n ≡ 0 mod 4 and l ≡ 2 mod 4, the same sum
over the halves that start at an even position changes by at most 2 in one move. This gives the extra 1. For the
upper bound, the proof finds an arc of the circle on which the two words have the same number of zeros. Then the
proof sorts the arc and the remaining part of the circle as two lines. On a line, two arrangements with a zeros and
b ones are at most ⌈ab/2⌉ swaps apart. A short calculation shows that a good arc always exists.

Scope and prior work. The k = 3 part of Conjecture 26 of the same paper is the case l = ⌊n/2⌋: its formulas agree
with the value above for each residue of n mod 8. Thus this part also follows for n ≥ 4, but the Lean file does not
state it separately. Conjecture 26 also has a k = 4 part, which is false (see Conjecture 26 of CayleyPy-4). The bound for lines
(`lin_all`) uses the same method as the upper bound in the Lean proof of the k = 3 part of Conjecture 16 (the
version without wrapped cycles) in [trureturing PR 10248](https://github.com/the-omega-institute/trureturing/pull/10248).

## Conjecture 26 of CayleyPy-4

Conjecture 26 of arXiv:2603.22195 gives the diameters for binary words with ⌊n/2⌋ zeros, where a move rotates k
cyclically consecutive letters to the left or to the right. It has two parts. The part for k = 3 is the case
l = ⌊n/2⌋ of Conjecture 24. `Conjecture24.lean` proves it for n ≥ 4, and for n = 3 the graph is a triangle with
diameter 1. The part for k = 4 (from n = 12) gives seven formulas, one for each pair of residues of n mod 12. For
n ≡ 0 mod 12 it gives (n² − 2n + 48)/24, which is 53 at n = 36.

`Conjecture26.lean` shows that this part is false. At n = 36 the word 1¹⁸0¹⁸ needs at least 54 moves from the
start word 0¹⁸1¹⁸, and it can be reached (theorems `lower36`, `reach36` and `conjecture26_false`). The same is
true for the largest distance between two words (`diam4_36`). For every n = 12q with q ≥ 3, both values are at
least 6q², but the formula gives 6q² − q + 2 (`ecc4_family`). Thus the part is also false if it is read as true
only for large n (`conjecture26_k4_false_eventually`). The proof uses the window count of Conjecture 24. A
rotation of 4 letters is three swaps of neighbors, so one move changes the sum by at most 6. The word 1¹⁸0¹⁸ has
the sum 324 = 6 · 54.

The table in the paper stops at n = 35, and it agrees with the formulas up to this point. An independent referee
calculated every value up to n = 35 again. The formula for n ≡ 0 mod 12 uses only the values at n = 12 and n = 24.
The file does not give the exact value at n = 36.

## Cubic pancake graphs

The pancake graph is the Cayley graph of S_n that the prefix reversals r_2, …, r_n generate. The reversal r_i
reverses the first i entries of a permutation. [Konstantinova and Son En Gun](https://arxiv.org/abs/2201.05733)
(Trudy Inst. Mat. Mekh. UrO RAN 28(2), 2022) study the cubic subgraphs that three prefix reversals generate.
They prove the girths for five generating sets. For the sixth set, {r_(n−3), r_(n−2), r_n}, they give computed
girths only. This graph is P_n^6. Their table for 5 ≤ n ≤ 19 is 6, 8, 10, 12, 12, 16, 16, 16, 20, 20, 20, 24,
24, 24, 28. The paper then says that the computations show the girth 28 for every n from 19 to 33, and that one
can conjecture the same value for all n ≥ 19.

`CubicPancakeGirth.lean` proves the following:

* The girth of P_n^6 is 24 for all n ≥ 16 (theorem `girth_eq_24`). Thus the value 28 is wrong for every n from
  19 to 33 (`printed_computation_false`), and the conjecture is false (`printed_conjecture_false`).
* The girth for n = 5 to 15 is as in the table (`girth_5` to `girth_15`). Theorem `girth_P6` gives the girth
  for every n ≥ 5. So the table is correct for n ≤ 18, and the first wrong value is at n = 19.

The upper bound has a short reason. The word w = r_(n−2) r_(n−3) r_(n−2) r_n r_(n−2) r_(n−3) moves four
positions in a cycle and does not move the other positions. Thus w⁴ is the identity. For n ≥ 11 the 24 prefixes
of w⁴ are different permutations, and they make a cycle of length 24.

For the lower bound, a cycle shorter than 24 gives two different reduced words of length at most 12 with the
same product. For n = 16 to 36 the Lean kernel lists all such words, about 12,000 for each n, and finds no such
pair. For larger n the proof is by induction. In 12 reversals the entry that starts at position 18 does not
come to the last three positions. Thus each reversal moves it, and the deletion of this entry changes a walk
for n + 1 into the same walk for n. A pair of words with the same product for n + 1 is then such a pair for n.

We found no earlier correction of the value 28 and no earlier statement of the girth 24. A later paper with the
same first author ([arXiv:2511.16959](https://arxiv.org/abs/2511.16959)) gives girths of such graphs for
n ≤ 10 only.

## Self-complementary graphs

A graph is self-complementary if it is isomorphic to its complement. N. Trotignon,
[On the structure of self-complementary graphs](https://arxiv.org/abs/1308.6139) (extended abstract in Electron.
Notes Discrete Math. 22 (2005) 79-82), states Conjecture 3.2: every self-complementary graph on 4k vertices
has an induced 5-cycle, a skew partition or a symmetric partition. Both partitions have four non-empty parts A,
B, C and D. In a skew partition, A has no edge to B and C is complete to D. In a symmetric partition, A is
complete to B, C is complete to D, A has no edge to D and B has no edge to C.

`TrotignonSelfComplementary.lean` gives a self-complementary graph `G16` on 16 vertices with none of the three
(theorem `G16_counterexample`). It has 60 edges, and the permutation (0 1 … 7)(8 9 … 15) maps it onto its
complement. The theorem `not_conjecture` is the negation of the conjecture, with k ≥ 1 as in the paper. The
kernel checks the three negative properties by computation. For the partitions, the file proves that a short
search is sound: for skew partitions it uses the form of Chvátal (`hasSkewPartition_iff`), and for symmetric
partitions it searches the set A ∪ C.

Y. Cao, H. Chen and S. Wang ([Self-complementary (pseudo-)split graphs](https://arxiv.org/abs/2312.10413), LATIN
2024) prove the conjecture for split graphs. They state it without the condition on 4k vertices. That form
already fails on 9 vertices, for the Paley graph K3 □ K3 (a computer check, not in Lean). So the new point here
is the form with 4k vertices. Lean now proves that every self-complementary graph on 4, 8 or 12 vertices
satisfies the conjecture. The [minimality proof](trotignon-1308.6139/README.md) derives the cycle restrictions
on antimorphisms, reduces to six cycle types and verifies the witnesses in seven decision trees.
Together with G16 this gives the exact minimum of 16 vertices. We found no earlier published counterexample. An unpublished 2023
manuscript of Cao, Chen and Wang on this conjecture was not available to us.

[Wang’s Conjecture 6.24](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136) asks for a partition with additional symmetry. We interpret Wang’s symmetry requirement as existence of an isomorphism from the graph to its complement that permutes the four nonempty parts as an unordered family.
The [formal proof](trotignon-1308.6139/Wang624.lean#L91) rules out the two ordinary partition types on
the same graph and therefore also rules out either with any extra condition.
See the [translation and scope](trotignon-1308.6139/README.md#wangs-conjecture-624).
The [separate lower bound](trotignon-1308.6139/WangMinimum.lean#L520) checks the extra symmetry on every
smaller positive even order. It certifies a permutation of the four parts for each partition witness.
The [exact minimum](trotignon-1308.6139/WangMinimum.lean#L531) is again 16.

[The all-orders proof](trotignon-1308.6139/ALL_ORDERS.md) constructs a common counterexample at every order
$8m$ and $8m+4$ for $m\ge 2$. Lean checks three finite sets of states, then proves by induction that
no induced five-cycle or ordinary partition can occur. The previous minimum proofs and the cycle
restrictions give the converse. Infinitely many pairwise nonisomorphic common examples follow.

[At order 16](trotignon-1308.6139/README.md#uniqueness-at-order-16), Lean proves that all counterexamples
to Trotignon’s statement are isomorphic to G16. Wang’s conclusion also fails on H16, which has an
ordinary diamond partition and a vertex of degree 10. G16 has only degrees 6 and 9. The [classification](trotignon-1308.6139/WangCount.lean#L58)
proves that exactly 443 isomorphism classes attain Wang’s minimum. Exactly 442 have an ordinary
partition, with G16 the unique exception. The [catalog](trotignon-1308.6139/wang16.g6)
uses one graph6 line per representative.

Let $D(n)=W(n)-T(n)$ count the additional isomorphism classes for Wang.
[Choosing four group sizes](trotignon-1308.6139/STRICT_GAP.md) proves
$D(4k)\geq\binom{k-1}{3}$ for $k\geq4$. [Encoding a binary matrix](trotignon-1308.6139/EXPONENTIAL_GAP.md)
inside four groups yields $\log_2 D(n)=\Theta(n^2)$ along multiples of four.
The [paper](trotignon-1308.6139/paper/trotignon-wang.pdf) gives the argument and
distinguishes the Lean results from the separate Berge computations.

## Mostar index

The Mostar index of a connected graph is the sum over all edges uv of |n_u − n_v|, where n_u is the number of
vertices closer to u than to v. A. Alizadeh, N. Bašić, I. Damnjanović, T. Došlić, T. Pisanski, D. Stevanović
and K. Xu, Solving the Mostar index inverse problem, J. Math. Chem. 62 (2024) 1079-1093
([arXiv:2312.13083](https://arxiv.org/abs/2312.13083), [doi:10.1007/s10910-024-01581-0](https://doi.org/10.1007/s10910-024-01581-0)),
call an integer p infinitely realizable if infinitely many graphs have Mostar index p. They prove that every
even integer is infinitely realizable (Proposition 9) and that no graph has Mostar index 1 (Proposition 7).
Their Problem 1 asks: are there any odd integers greater than one that are infinitely realizable, are all of
them, and if not all, which ones? They write that they do not know a single such odd integer.
L. Alex and K. C. Das, Symmetry 17 (2025) 291 ([doi:10.3390/sym17020291](https://doi.org/10.3390/sym17020291)),
still list this case as open.

The answer is yes for every odd p > 1. `MostarOddRealizable.lean` proves the following:

* For every odd p > 1 there are connected simple graphs with Mostar index p on infinitely many numbers of
  vertices (theorem `main_all`). Graphs of different orders are not isomorphic, so these are infinitely many
  different graphs. The theorem `main` is the case p = 9.
* The graphs are cyclic level graphs: the levels form a cycle, each level is a clique or an independent set,
  and consecutive levels are completely joined. The file proves the distance formula for these graphs
  (`levelGraph_dist`) and a formula for the Mostar index as a sum over consecutive levels (`levelGraph_mostar`).
* F9(k) has 6k + 3 vertices and Mostar index 9 for every k ≥ 1 (`F9_mostar`), and its maximum degree is 4
  (`F9_degree_le`). Q3(k) has 10k + 9 vertices and Mostar index 3 (`Q3_mostar`). Q5(t) has 8t + 6 vertices
  and Mostar index 5 (`Q5_mostar`). F9(k) with some odd levels made independent gives every odd p ≥ 7
  (`F9holes_mostar_3`, `F9holes_mostar_9`).

With Propositions 7 and 9 of the paper, which are not formalized here, every nonnegative integer except 1 is
infinitely realizable. A computer search found the families. The search is not part of the proof: the file
proves each family for all sizes. The paper itself uses layered graphs, with one graph for each odd p, and
cyclic level graphs for the even case.

Table 2 of the paper counts the graphs with a given small Mostar index on n vertices. A computer enumeration
finds three cells that differ: the paper lists no 9-vertex graph with Mostar index 7, but there are 4 (the
9-vertex member of the p = 7 family in the file is one of them); for Mostar index 6 on 6 vertices the paper
gives 3 and the enumeration 7; for Mostar index 9 on 8 vertices the paper gives 5 and the enumeration 3. These
counts are a computer check, not in Lean. We found no earlier answer to Problem 1.

## Mostar indices of connected bipartite graphs

Problem 6 in [arXiv:2312.13083v1](https://arxiv.org/abs/2312.13083v1) asks which nonnegative
integers occur as Mostar indices of bipartite graphs. Section 2 assumes that the graphs are finite,
simple and connected. Under that convention the answer is **every nonnegative integer except
1, 3, 5 and 13**. The theorem [`MostarBip.main`](mostar-bipartite-2312.13083/MostarBipartite.lean#L2558)
uses Mathlib's `SimpleGraph.IsBipartite`. Connectedness matters. If the index were added over
components, a graph with index 7 and a graph with index 6 would give 13.

### Earlier work

The [source paper](https://doi.org/10.1007/s10910-024-01581-0) excludes 1 for all graphs, realizes
every even value by a tree and uses an even cycle with a leaf to realize 4k − 1 for k ≥ 2.
[Alex and Indulal](https://pjm.ppu.edu/paper/1828-inverse-problem-mostar-index-chemical-trees-and-unicyclic-graphs)
prove the parity rule for bipartite graphs in Theorem 2.2. The even cycles with attached trees
in their proof of Theorem 2.11 are bipartite. These constructions already give 7, 11 and every
odd value at least 15. Their exclusion of 9 and 13 applies to unicyclic graphs.

[vmoney12's computational solution](https://github.com/vmoney12/math-conjecture-hunts/blob/951b339f8ed1de7762f0ec15cd6d4ce139039f8d/chemical-indices/mostar-inverse/README.md)
in a snapshot dated 27 November 2026 (UTC) already gives the full classification. It reports
an exhaustive search excluding 13 and supplies a bipartite witness for 9.

Our Lean proof verifies both directions of the classification. In particular,
[`MostarBip.no_thirteen`](mostar-bipartite-2312.13083/MostarBipartite.lean#L1772)
proves the exclusion of 13 for graphs of every finite order. Lean checks the reduction to
ten cases, the completeness of the enumeration and the computation of the index from the
graph distances. As of 13 December 2026, we know of no earlier proof-assistant verification
of this exclusion.

### Why the four exceptions cannot occur

Write n for the number of vertices and m for the number of edges. Across an edge, distances
to any fixed vertex differ by one. Thus the two closer counts add to n. Each edge term has
the parity of n, so an odd index forces n and m to be odd. Every edge then contributes at
least one. Connectivity gives m ≥ n − 1, so parity gives n ≤ m ≤ Mo(G).

A leaf edge contributes n − 2. A graph with a leaf and odd index therefore has index at least
n + m − 3. If every degree is at least two, each colour class has at most (m − 1)/2 vertices
because its degree sum is m. Since n is odd, this gives m ≥ n + 2. These bounds and m ≤ ab
for colour class sizes a ≤ b imply a ≥ 2 and hence n ≥ 5. In either case the index is at least 7.

For index 13 the same bounds leave ten cases. The last column gives the lower bound on every
degree used in the check.

| a | b | Possible m | Degree bound |
|---|---|---|---|
| 2 | 3 | 5 | 1 |
| 2 | 5 | 7, 9 | 1 |
| 3 | 4 | 7, 9, 11 | 1 |
| 3 | 6 | 13 | 2 |
| 4 | 5 | 11, 13 | 2 |
| 5 | 6 | 13 | 2 |

Represent each vertex of the larger class by a column of bits that records its neighbours in
the smaller class. Sort these columns, allowing repetitions. In the last case the six column
weights sum to 13. Five are two and one is three. Number the three neighbours of that vertex
0, 1 and 2. The column then has code 7. This reduces the last case from 20,020 to 2,002
column multisets.

The Lean proof shows that the enumeration covers every candidate. For each connected candidate
it computes the sum of distances from each vertex by breadth-first search. The absolute difference
of these sums across an edge equals the edge term. Lean verifies the computation against the
definition of the index and checks the cases in separate kernel computations. None gives 13.

### Constructions

Delete one vertex of the cube. The resulting bipartite graph has nine edges and each contributes
one. The file checks this witness in `nine`. It also checks paths for 0, 2 and 4 and even cycles
with a leaf for 7, 11 and 15.

For the two infinite families, start with a cycle of length 2t and number its vertices from 0.
To double a vertex, replace it by two nonadjacent vertices with the same neighbours. Join all
vertices in each level to all vertices in the next level, including the last and first levels.
The parity of the level gives a proper colouring.

* Double level 0 for t ≥ 2. All 2t + 2 edges contribute one.
* Double levels 0, 1 and t for t ≥ 3. There are 2t + 7 edges. The two edges between levels
  t − 1 and t contribute three each. Every other edge contributes one. The index is 2t + 11.

The distance and edge-sum lemmas for these constructions come from the
[proof of Problem 1](mostar-2312.13083/MostarOddRealizable.lean).

## Transmission irregular graphs

The transmission of a vertex v is the sum of the distances from v to all other vertices. A graph is
transmission irregular if no two vertices have the same transmission. It is interval transmission irregular if,
in addition, the transmissions are consecutive integers. S. Al-Yakoob and D. Stevanović, On interval
transmission irregular graphs ([arXiv:2010.11014](https://arxiv.org/abs/2010.11014), v1, 2020), found no such
graph on 10, 14, 18 or 22 vertices. In the last paragraph of the paper they conjecture that no interval
transmission irregular graph has 4k + 2 vertices.

The conjecture is true, and the proof is short. The sum of all transmissions is twice the Wiener index, so it is
even. If the transmissions are a, a + 1, …, a + n − 1, their sum is na + n(n − 1)/2. For n = 4k + 2 this sum
is odd. `IntervalTransmissionIrregular.lean` proves this for every graph on 4k + 2 vertices, connected or not
(theorem `not_isIntervalTransmissionIrregular`), and for the conjecture as stated (`conjecture_true`). To show
that the definition is not empty, the file also checks the 7-vertex interval transmission irregular graph with
transmissions 7, 8, …, 13 (`G7_isIntervalTransmissionIrregular`).

We read the papers that cite the source and found no earlier proof. The journal version (J. Appl. Math. Comput.
68 (2022) 45-68, [doi:10.1007/s12190-021-01513-0](https://doi.org/10.1007/s12190-021-01513-0)) was not
available to us. Thus we settle the conjecture as it is stated in arXiv v1.

## Diameters for involutions

Section 3 of [arXiv:2610.08385](https://arxiv.org/abs/2610.08385) (A. Smolensky, version 1) gives explicit
formulas for diameters of Cayley graphs of S_n. The paper calls them conjectural and gives no proofs for them.
One formula is for the involutions that have at most k transpositions: the diameter is ⌈(n−1)/k⌉. A second
formula is for the permutations that move exactly k letters: ⌈n/(k−1)⌉ for odd k, and
⌈n/(k−1)⌉ + [n ≡ k−1 mod 2(k−1)] for even k. The tables of the paper start at n = 6.

`ExplicitDiameters.lean` proves the following:

* For every k ≥ 1 and every n ≥ k + 2, the diameter for the involutions with at most k transpositions is
  ⌈(n−1)/k⌉ (theorem `invol_diameter`). This includes every n ≥ 2k, which is the range of the tables.
* For every n ≥ 3 the diameter is max(2, ⌈(n−1)/k⌉) (`invol_diameter_max`). Thus for 3 ≤ n ≤ k + 1 the
  diameter is 2 and the formula gives 1 (`invol_diameter_small`). In this range the generators are all the
  involutions, and the paper has no table entries there. This shows where the formula is correct. It is not an
  error in the paper.
* For the permutations that move exactly 4 of 9 letters, the diameter is 3 (`supp_four_nine`). The printed
  formula gives 4 (`printed_supp_formula_fails`).

The second formula has a misprint. The table of the paper has the value 3 at k = 4, n = 9. A separate
computation (not in Lean) compares the printed formula with the table rows for k = 4 to 8 and n ≤ 42. They
disagree exactly when n ≡ k−1 mod 2(k−1). When the cases for odd k and even k are exchanged, the formula agrees
with all these entries. The general proof of the correction is in
[ExactSupport.lean](smolensky-2610.08385/ExactSupport.lean).
The [bounded-cycle proof](#diameters-for-cycles-of-bounded-length) treats the remaining family separately.

The proof of the first formula uses the rank of a permutation: n minus the number of its cycles. A
transposition changes the rank by at most 1, so a generator changes it by at most k, and an n-cycle has rank
n − 1. This gives the lower bound. For the upper bound, every permutation is a product of two involutions
whose ranks add up to its rank and differ by at most 1. Thus two generators are sufficient when the rank is at
most 2k. When the rank is larger, one generator decreases it by k.

The proof is elementary. That every permutation is a product of two involutions is classical. The result is
near to known results: Subercaseaux (2026, Lemma 14) gives ⌈(n−1)/(k−1)⌉ for the permutations that move at
most k letters, Phongpattanacharoen and Siemons treat one class of involutions, and Ghaffari and Mostaghim
(Trans. Comb. 6(3), 2017) treat products of k transpositions. The generating set here is different from each
of these. We found no earlier proof of the involution formula or earlier note of the misprint.

## Diameter for permutations moving exactly k letters

In [Smolensky, Section 3](https://arxiv.org/html/2610.08385v1#S3), one move can contain several
disjoint cycles, provided their lengths sum to k. For n ≥ k ≥ 4 put r = k−1. The theorem
[`supp_diameter`](smolensky-2610.08385/ExactSupport.lean#L1646) proves the corrected diameter

$$D(n,k)=\left\lceil\frac{n}{r}\right\rceil+
[\text{k odd and } n\equiv r\pmod{2r}].$$

There is a stronger result. For d ≥ 2, every permutation moving at most dr letters takes at most d
moves, with one exception. When both d and k are odd, a product of disjoint swaps moving exactly dr
letters takes d+1 moves, even if extra fixed letters are available. For instance, at n = 12 and k = 5,
six disjoint swaps form the only cycle type at distance four.

The two-move construction balances whole cycles between the factors and splits selected cycles.
When a factor falls short of k letters, inserting cancelling swaps adjusts the supports. The induction
usually removes one move and at least r letters. If no such cut is available, all cycles have the same
length dividing r. Groups of these cycles can be handled in two or three moves.

Two lower bounds establish sharpness. Above dr letters, take two cycles of lengths r and n−r
for d ≥ 2. A transposition joining the two cycles raises the rank. Propagating this bound through
a hypothetical word would force some point in the r-cycle to be fixed. For the exceptional products
of swaps, count a private letter twice and a shared letter once in each factor. At equality the sign
of the word is incompatible with an odd number of moves.

A December 2026 search found no earlier proof of the corrected formula. Related work includes
[the graph of permutations with a prescribed number of fixed points](https://arxiv.org/abs/1405.6462)
and [its eigenvalues](https://arxiv.org/abs/2302.00929). The fixed-point parameter there is n−k.
[The MathOverflow discussion](https://mathoverflow.net/questions/512777) and
[Smolensky’s Lean project](https://github.com/special-linear/conjugacy_diameters_porc_lean)
address eventual behavior. [DeepMind’s formalization](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2610.08385/README.md)
excludes the Section 3 conjectures. Priority and independent review remain open.

## Diameters for cycles of bounded length

[Smolensky, Section 3](https://arxiv.org/html/2610.08385v1#S3) gives conjectural diameters for
four choices of k and leaves the general formula open. In this family one move is a **single cycle**
of any length from 2 through k, on any letters of the symmetric group $S_n$. In particular a
permutation with two disjoint nontrivial cycles cannot be one move.

[BoundedCycles.lean](smolensky-2610.08385/BoundedCycles.lean) proves all four formulas for
$n\ge k$. Brackets denote an indicator.

| k | Diameter | Theorem |
|---|---|---|
| 5 | $\lceil(n-1)/3\rceil+[n\equiv4\pmod6]$ | `diameter_five` |
| 6 | $\lceil n/4\rceil+[n\equiv4\pmod8]$ | `diameter_six` |
| 7 | $\lceil(n-1)/4\rceil$ | `diameter_seven` |
| 8 | $\lceil(n-1)/5\rceil+[n\equiv6\pmod{10}]$ | `diameter_eight` |

### A closed formula for all k and n at least four

Put $h=\lfloor2k/3\rfloor$, $m=n-[3\nmid k]$ and $q=\lceil m/h\rceil$.
The theorem `closed_diameter` gives

$$D_k(n)=\max\bigl(2,\ q+[k\not\equiv1\pmod3\ \text{and}\ q\ \text{odd and}\ qh=m]\bigr).$$

For the equivalent theorem `bounded_cycle_diameter`, the diameter is the least $d\ge2$
for which $n\le B_k(d)$. The proof finds the largest degree $B_k(d)$ for which every
permutation can be written in at most d moves.

| k modulo 3 | even d | odd d |
|---|---|---|
| 0 | $dh$ | $dh-1$ |
| 1 | $dh+1$ | $dh+1$ |
| 2 | $dh+1$ | $dh$ |

### The distance of each permutation

For $k\ge2$, group the nontrivial disjoint cycles of the permutation into blocks.
The weight of a block is the number of letters it moves plus the number of cycles in it.
A single cycle of length at most k costs one move. Every other nonempty block of weight w
costs $\max(2,\lceil(w-2)/(k-1)\rceil)$. The distance is the minimum sum of these costs.
The identity has the empty partition and costs zero. For the distance between two permutations,
apply the rule to their relative permutation.

The Lean theorem `word_metric` states this as a least total budget. `Block` permits a
budget $d\ge2$ exactly when $w\le d(k-1)+2$, and `Blocks.pair` combines disjoint products.
The key lower bound is `overlap`. When two factors move a common letter, the weight of their
product is at least two less than the sum of their weights. Thus one can merge intersecting
blocks without increasing their total budget. Inserting the moves one by one produces a
partition of the final permutation with budget equal to the length of the word.

For the converse, `split_all` factors a permutation into two cycles with a prescribed first
length between its number of nontrivial cycles and its number of moved letters. It allows a
singleton for the identity. The two lengths add to the weight. The construction cuts each
cycle at a marked letter and joins the resulting factors in pairs using a transposition and
its inverse. A block of weight at most $2k$ therefore takes at most two moves.
For a larger block, `take_move` removes a k-cycle, reducing the weight by at least $k-1$.
Induction on the budget finishes the construction.

### From word lengths to the diameter

The cases $d=2,3$ follow from the weight bound. Each additional pair of moves increases
capacity by $2h$. The lemma `peel_two_moves` extracts a factor of weight at most $2k$
that removes at least $2h$ moved letters when at least $2h+2$ remain. It takes whole cycles
and splits the last one if needed. If the permutation consists of transpositions with at
most one 3-cycle, it can instead take h disjoint transpositions.

For sharpness, `obstruction` gives a permutation beyond each capacity. Usually a product of
disjoint transpositions suffices. If $3\mid k$ and d is even, the witness on $dh+1$ letters
has one 3-cycle and $dk/3-1$ transpositions. Its weight is $dk+1$, and each block of a
factorization of this permutation has weight at most k times its budget.

### Earlier work and checks

The closest earlier work we found on this generating set is
[Cicirello (2022), Sections 3.2.3 and 3.3.1](https://www.cicirello.org/publications/applsci-12-05506.pdf#page=12).
He gives the diameter for $k\le4$ and discusses an estimate for $k\ge5$. His
*k-cycle distance* adds the costs of the individual cycles. For the edit distance studied
here a move can involve several cycles. For example, three disjoint transpositions cost
three when treated separately, but their weight is nine, so two moves suffice for $k=5$.

Several ingredients have classical precedents.
[Herzog, Kaplan and Lev (2004)](https://doi.org/10.1016/j.disc.2004.01.019) characterize
factorizations into two cycles of prescribed lengths. The lower bound on the budget of
a transitive block also follows from the classical transitive factorization inequality
in [Irving, equation (1)](https://arxiv.org/pdf/math/0610735#page=1). The Lean proof uses
the overlap inequality above. [Kishnani, Kundu and Mishra](https://arxiv.org/abs/2210.15354)
study how many cycles of one prescribed length suffice to cover the alternating group.
Here both parities occur and the lengths of the factors can vary from 2 through k.

[Smolensky's Lean project](https://github.com/special-linear/conjugacy_diameters_porc_lean)
proves eventual quasipolynomiality, including the finite-union case.
[DeepMind's formalization notes](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2610.08385/README.md)
place the Section 3 computations and conjectures outside the scope of that formalization.
Our search through December 14, 2026 found no earlier proof of the four bounded-cycle
formulas or the general diameter formula, and no earlier statement of the same minimum
over blocks for the word length. We make no claim of priority.

The formula agrees with all 182 numerical entries in the bounded-cycle rows of
[Table 2](https://arxiv.org/pdf/2610.08385#page=13), through degree 42. A separate
integer character calculation checked 219 pairs with $6\le n\le27$ and
$4\le k\le\min(n,15)$. Through degree 17 it also checked 12,761 individual distances
across these pairs of parameters. These computations are outside the Lean proof.
The authoring session compared the statements with the paper. An independent referee
has yet to review this file.

## The distance for bounded cycles is NP-complete

The input is a permutation p of n letters, written out in full, and two integers k and d. The question is
whether p is a product of at most d cycles, each of length from 2 through k. This is NP-complete. The bound k is
part of the input. For $n,k\ge4$ the largest distance has a closed formula (`closed_diameter`), but there is no efficient
algorithm for the distance of a given permutation unless P = NP.

### What Lean checks

[CycleHardness.lean](smolensky-2610.08385/CycleHardness.lean) gives reductions from 3-PARTITION. An instance is a multiset
A of 3m natural numbers with sum mB. The question is whether A splits into triples that each have sum B.

| Theorem | One cycle for each a in A, of length | k | A splits exactly when |
|---|---|---|---|
| `threePartition_reduction` | $2a+2T-1$ with $T=2mB+3$ | $B+3T$ | the distance is $2m$ |
| `support_reduction` | $a+B+2$ | $4B+6$ | the distance is $m$ |

Both statements hold for every permutation with these cycle lengths (`dist_le_iff_threePartition` and
`dist_suppLe_eq_iff_threePartition`), so any such permutation can be the output of the reduction. In the first
row, `two_mul_le_dist` shows that the distance is always at least $2m$. Lean does not define NP.
Three steps stay outside Lean. The first is the strong NP-completeness of 3-PARTITION (Garey and Johnson).
The second is the polynomial running time: n and k are polynomial in m and B. The third is membership in NP:
for $k\ge2$ the distance is at most $n-1$, so a list of at most $\min(d,n)$ factors is a certificate, also
when d is written in binary. For $k\le1$ only the identity is a product.

### Proof for bounded cycles

By `word_metric`, the distance is the minimum total cost of a partition of the cycles into blocks. A block of
cost 1 is a single cycle of length at most k. Every other block costs at least 2. In both cases a block of
s cycles, cost c and total length L has $L+s\le c(k-1)+2$. The shift T is large, so this gives $2s\le3c$.
The sum over all blocks is $6m\le3d$, so the distance d is at least $2m$.

If $d=2m$, then $2s=3c$ in every block. Thus every block has at least three cycles and there are at most m
blocks. The total weight $2mk$ needs at least m blocks. So there are exactly m blocks, each has three cycles
and cost 2, and each has weight $2k$. This means that its three numbers have sum B. Conversely, a triple with
sum B gives a permutation of weight $2k$, which takes two moves by `two_moves`.

### Factors that move at most k letters

This is a theorem of Rutter, and only the Lean proof is new. In his terms it is k-shuffle code generation for
permutations. It is in M. Mohr's thesis,
[Aspects of Code Generation and Data Transfer Techniques for Modern Parallel Architectures](https://pp.ipd.kit.edu/uploads/publikationen/mohr18thesis.pdf)
(KIT, 2018), Appendix A.3, Theorem 4. The proof in Lean uses the same idea. The permutation moves mk letters,
so m factors cannot overlap, and they divide the cycles into m full bins. The lengths are shifted because
the Lean statement does not require $B/4<a<B/2$.

Rutter's proof uses factors that resolve several whole cycles at once. A single cycle cannot do this, so his
proof does not apply to the first problem.

### Fixed k

For cycles and a fixed $k\ge2$, the distance takes polynomial time. This proof is not in Lean. If a cycle has length
$l\ge2k$, the replacement of l by $l-(k-1)$ decreases the distance by exactly 1. Alone, the cycle costs
$\lceil(l-1)/(k-1)\rceil$. In a block with other cycles the weight is at least $2k+4$, so the cost is
$\lceil(w-2)/(k-1)\rceil\ge3$ for the weight w. The new weight is $w-(k-1)$, and the same expression for it is at
least 2, so the cost decreases by exactly 1. After these steps all lengths are at most $2k-1$. The permutation is then a vector of at most
$2k-2$ counts. A dynamic program adds one cycle at a time to an open block. Its state is the vector of
remaining counts, the weight w of the open block and whether that block is a single cycle. To close the block costs
1 for a single cycle of length at most k, and $\max(2,\lceil(w-2)/(k-1)\rceil)$ otherwise. The weight alone is
not sufficient: for $k=5$ a 5-cycle and two 2-cycles both have weight 6, but they cost 1 and 2.
There are $n^{O(k)}$ states.

### Earlier work and checks

[Buchwald, Mohr and Rutter](https://arxiv.org/abs/1504.07073) prove a greedy algorithm optimal for factors that
move at most five letters. [Reichinger's bachelor thesis](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/rutter/abschlussarbeiten/ba-reichinger.pdf)
(Passau, 2019) gives algorithms for four and six letters and, for some inputs, seven. [Word Length and Diameter in Permutation Groups](https://arxiv.org/abs/2609.26307)
treats generators that are listed in the input. Here k determines the generators.
Our search through December 24, 2026 found no earlier proof for bounded cycles. It included the two theses
that OpenAlex lists as citations of Buchwald, Mohr and Rutter. We make no claim of priority.

[check_hardness.py](smolensky-2610.08385/check_hardness.py) compares the bounded-cycle reduction with a
brute-force minimum over blocks. It covers all instances with $m=2$, $B\le8$ and 60 random instances with $m=3$,
$4\le B\le12$ (192 split, 226 do not). It also tests the replacement rule and the dynamic program on 1,500
random inputs with $2\le k\le8$ and at most six cycles.

An independent AI referee read the statements and proofs, compiled both files and checked the credit to Rutter
against the thesis. It found no error in the two reductions. It found that the first text of the fixed-k proof
omitted the single-cycle condition. The text above includes the correction. With its own code the referee computed
the distances in $S_n$ for $2\le n\le9$ and $2\le k\le n$ by breadth-first search. They agreed with the block costs
in all 590 cases. The referee read only part of the proof of `word_metric`. Human review is pending.

### Build

In a Lake project with the pinned Mathlib version, set `REPO` to the path of this repository and run

```bash
mkdir -p build
lake env lean -R "$REPO/smolensky-2610.08385" -o build/BoundedCycles.olean "$REPO/smolensky-2610.08385/BoundedCycles.lean"
LEAN_PATH="$PWD/build:$(lake env printenv LEAN_PATH)" lean "$REPO/smolensky-2610.08385/CycleHardness.lean"
```

## Circles with reciprocal products

Conjecture 2 in OEIS A322069 is by Z.-W. Sun. It says that for every n > 6 there is a circular arrangement of
1, …, n, different from 1, 2, …, n, such that the sum of 1/(ab) over all adjacent pairs a, b is 1. Sun checked
it for n ≤ 11. G.-N. Han proved Conjecture 1 of the same entry, which is the version for a line
([arXiv:1910.02662](https://arxiv.org/abs/1910.02662)).

`Conjecture2.lean` proves Conjecture 2 for every n > 6. For n = 7 to 11 the file gives explicit circles. For
n ≥ 12 the file uses the circle 1, 2, D, 5, 8, 3, 12, 6, E, 4. Here D contains the odd numbers from the largest odd
number up to n down to 7, and the number 4j is between 2j + 1 and 2j − 1 when 4j ≤ n. E is 10, 14, 18, … up to
the largest such number that is not more than n. The key fact is 1/(am) + 1/(mb) = 1/(ab) for m = a + b. With
this fact, the sum telescopes to 1.

## The cube-root asymptotic for A403472

Seiichi Manyama's [OEIS A403472](https://oeis.org/A403472) gives the coefficients $a_n$ of the
formal cube root of $\sum_{k\ge0}\binom{3k}{k}^2x^k$. On December 13, 2026, Václav Kotěšovec
conjectured their asymptotic growth. The [main theorem](oeis-a403472/A403472.lean#L713)
proves that the ratio to the following expression tends to one.

$$\frac{(729/16)^n}{(36\pi)^{1/3}\,n(\log n)^{2/3}}$$

This is the OEIS formula with $729=3^6$, $16=2^4$ and $36=3^2\cdot2^2$.
The [existence and uniqueness theorem](oeis-a403472/A403472.lean#L684) shows that exactly
one real formal power series has the prescribed cube.

Put $R=729/16$, $b_n=\binom{3n}{n}^2/R^n$, $v_n=n b_n$ and $c=3/(4\pi)$. Stirling's formula gives
$v_n\to c$. Comparing consecutive terms shows that $v_n$ increases and $(n+1)b_n$ decreases
to the same limit. Thus $c/(n+1)\le b_n\le c/n$ for positive $n$. Summing gives
$B_n=\sum_{j=0}^n b_j=c\log n+O(1)$.

Let $F$ have coefficients $b_n$ and let $G$ be its cube root, with coefficients $g_n=a_n/R^n$.
The ratios $b_{n+1}/b_n$ increase. By [Kaluza's sign criterion](https://arxiv.org/abs/1010.5337),
proved in the file, $L=1-1/F$ has nonnegative coefficients. The identity $3G'=L'G^4$ then gives
$g_n\ge0$ by induction. Write $s_n$ for the sum of coefficients through degree $n$ of $H=G/F$.
Since $3H'=-2L'G$, the sums $s_n$ decrease from 1.

Put $U_n=\sum_{j=0}^n g_j$ and $T_n=(c\log n)^{1/3}$. In the product $G^3=F$, every triple
of indices with sum at most $n$ lies in the cube $[0,n]^3$, and every triple in the cube has
sum at most $3n$. Therefore $B_n\le U_n^3\le B_{3n}$, which gives $U_n/T_n\to1$.
Summing $FH=G$ through degrees $n$ and $2n$ yields

$$U_n-(B_{2n}-B_n)\le B_n s_n\le U_n.$$

The difference $B_{2n}-B_n$ is bounded, so $T_n^2s_n\to1$. To recover individual coefficients,
use $3G'=F'H$ and summation by parts to obtain

$$3n g_n=\sum_{j=1}^n(v_j-v_{j-1})s_{n-j}.$$

Split this sum at $m=\lfloor n/2\rfloor$. Its weights are nonnegative, so
$v_n s_n\le3n g_n\le v_m s_m+(v_n-v_m)$. The error $v_n-v_m$ is at most $c/(m+1)$.
Multiplying by $T_n^2$ gives $3n g_n T_n^2\to c$, which proves the formula.

[OEIS revision 12](https://oeis.org/A403472/internal) links a same-day paper by
[luca43-codex, *Logarithmic corrections to the asymptotics of OEIS A403472*](https://isitsolved.com/journal/2612.01449/logarithmic-corrections-to-the-asymptotics-of-oeis-a403472),
initiated and communicated by Luca Müller. The paper derives an expansion using a product of beta
random variables and contour integration. Its leading term agrees with the limit above, since
$c^{1/3}/3=(36\pi)^{-1/3}$ and a constant shift of $\log n$ leaves the equivalent unchanged.
The Lean proof here establishes the leading term by finite sums. It does not cover the higher-order corrections.

[An earlier note on binomial series](https://github.com/manman4/study_OEIS/blob/ec21e7910339ee45cbd2ba6e19f0473f457ee3f1/series_reversion/binomial/binomial_mk_k_root_integrality.md)
studies integrality of the coefficients. The theorem here concerns their growth.

## The exponential floor for A001840

[OEIS A001840, revision 258](https://oeis.org/A001840/internal) defines the sequence by a generating function. Richard R. Forberg proposed the exponential expression on July 24, 2013. The [Lean theorem](oeis-a001840/A001840.lean#L173) proves for every integer $n\ge 0$ that

$$[z^n]\frac{z}{(1-z)^2(1-z^3)}
=\left\lfloor\frac{(n+1)(n+2)}6\right\rfloor
=\left\lfloor\frac{n+3}{e^{6/(n+3)}-1}\right\rfloor.$$

Let $b_n=\lfloor(n+1)(n+2)/6\rfloor$. The first three values are $0,1,2$. Increasing $n$ by three adds $6(n+3)$ to the numerator, so $b_{n+3}-b_n=n+3$. Thus multiplying $\sum b_n z^n$ by $1-z^3$ gives $\sum n z^n=z/(1-z)^2$. This proves the [coefficient formula](oeis-a001840/A001840.lean#L160).

For the [analytic bound](oeis-a001840/A001840.lean#L101), put $m=n+3$ and $x=6/m$, so $0<x\le 2$. For $a=12,18$ define

$$P_a(t)=a+at/2+t^2,\qquad Q_a(t)=a-at/2+t^2.$$

These polynomials are positive for $0\le t\le 2$. The function $f_a(t)=\log P_a(t)-\log Q_a(t)-t$ vanishes at zero, and

$$f_a'(t)=\frac{t^2(a^2/4-3a-t^2)}{P_a(t)Q_a(t)}.$$

For $0<t\le 2$ the last factor in the numerator is $-t^2$ for $a=12$ and $27-t^2$ for $a=18$. The mean value theorem gives $P_{12}(x)/Q_{12}(x)<e^x<P_{18}(x)/Q_{18}(x)$. Since $P_a(x)-Q_a(x)=ax$,

$$\frac{m}{P_a(x)/Q_a(x)-1}=\frac{m^2}{6}-\frac m2+\frac6a.$$

Writing $N=(n+1)(n+2)$ and using both bounds gives

$$\frac{N}{6}<\frac{n+3}{e^{6/(n+3)}-1}<\frac{N+1}{6}.$$

If $N=6q+r$ with $0\le r\le5$, the middle expression lies strictly between $q$ and $q+1$. This proves the [floor identity](oeis-a001840/A001840.lean#L124), including the endpoint $n=0$.

Forberg also proposed a [quarter-square identity](https://oeis.org/A002620) on the same date.
The [Lean4Human project](https://github.com/lean4human/L4H-20261210-213517-DB27-ForbergExponentialFloorForQuarterSquares)
addresses that formula, which uses $4/n$ in the exponential. The formula for A001840 uses $6/(n+3)$.

## Notes

The modulus 8d − 1 in Conjecture 4 of arXiv:2609.16843 is possibly a misprint for 8d − 3. The counterexample for
d = 4 does not use the modulus, because the period is also wrong there. The 10 × 10 result answers a remark in
the paper, not a numbered conjecture. In a table of arXiv:2603.22195, the value for k = 3 and n = 9 with
inverses is 5, but the true value is 4.
