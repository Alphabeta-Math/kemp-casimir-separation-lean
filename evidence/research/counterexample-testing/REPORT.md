# Independent bounded tests of Kemp Conjecture 1

Source read: original `/tmp/ym-target-review/kemp.pdf`, arXiv:2305.06768v2 (14 March 2024), §§2–5, with PDF text extraction `/tmp/ym-target-review/kemp.txt`. Equation (5.23) was re-extracted directly from original PDF page 17 (printed page 16); that page is retained as `original-page17.png`. This report gives computational evidence and exact source corrections; bounded searches are not proofs.

## Formulation and conventions

For two distinct partitions λ,μ of the same n, pad both to a common length N. Put a_i=λ_i−i+C and b_i=μ_i−i+C, for any common C. The cumulative difference D_j=Σ_{i≤j}(λ_i−μ_i) is unchanged by the shift. Let s be the number of changes of sign of the nonzero D_j, omitting zeros. The conjecture's equivalent moment endpoint is that some degree d in 2,…,s+2 has Σa_i^d≠Σb_i^d. The first differing degree is invariant under common zero padding before shifting and under common C, by the triangular binomial identity. Physical U(N) states require N at least the maximum partition length.

For descending equal-length lists a,b of equal sum, the proposed hinge is that H(t)=Σ(a_i−t)_+−Σ(b_i−t)_+ has at most s changes of sign. The exact tests evaluate H at its knots, the union of list entries. Since H is continuous and affine between consecutive knots and zero outside their extreme interval, the sequence of nonzero values at knots captures all its sign changes, including crossings between knots. This remains true with repeated list entries.

## Reproducible results

Run `python3 /tmp/kemp-casimir-testing/test_conjecture.py`, then `python3 /tmp/kemp-casimir-testing/test_cycle_sums.py`, then `python3 /tmp/kemp-casimir-testing/test_rationals.py`. All arithmetic is exact Python integer or Fraction arithmetic. Full results are in `results.json`, `cycle-results.json`, and `rational-results.json`.

* All 341,967,682 distinct same-n partition pairs, for 2≤n≤35, satisfy the moment endpoint. Of these, 340,799,198 pairs have unequal degree-2 moments and automatically satisfy the bound s≥0. The remaining 1,168,484 collision pairs were individually checked for cumulative sign changes and first differing moment. Computing through degree 9 was sufficient for every pair in this range; no pair was silently dropped if those degrees failed to separate it.
* 12,312 exact common-padding/common-shift checks on selected collision pairs verified the hinge and invariance of the first distinguishing degree. The common zero-padding amounts were 0,1,5; common shifts were −17,0,N+padding+3. Selection: all collision pairs n≤15 plus the first 1,000 such pairs at n=35.
* The hinge and moment endpoint hold on all 82,441 distinct equal-sum pairs of descending integer lists of lengths 2,…,7 with entries in {0,…,6}. Duplicate entries are included. The maximum hinge sign-change count encountered was 3.
* They also hold on 19,993 unequal seeded random integer-list pairs, lengths 2,…,30. Initial entries range from −100 to 100; the last entry of b enforces equal sums and can lie outside this range.
* They hold on 2,996 unequal seeded random exact-rational list pairs of lengths 2,…,12. Initial numerators range from −30 to 30 and denominators from 1 to 9; the final entry again enforces equal sums. Both random tests use seed 230506768.
* An independent cycle-sum calculation uses the Frobenius single-cycle formula in exact rational arithmetic. It agrees with directly enumerated Murnaghan–Nakayama rim hooks on all 2,375 class-sum eigenvalues for partitions 2≤n≤12 and cycles 2≤k≤n. For all 6,188 partition pairs in that range, the first distinguishing cycle index equals the first distinguishing shifted moment degree. Zero padding by two rows was checked on these eigenvalues.

The tests found no counterexample. They do not establish a universal theorem or that the proposed proof has no gap.

## Small sharp examples

The following partition pairs attain first differing degree d=s+2:

| n | λ | μ | s | d |
|---|---|---|---|---|
| 6 | (4,1,1) | (3,3) | 1 | 3 |
| 15 | (7,4,2,2) | (6,6,1,1,1) | 2 | 4 |
| 24 | (8,4,4,4,1,1,1,1) | (7,7,2,2,2,2,2) | 3 | 5 |

For the n=6 pair, common length 3 and C=0 give a=(3,−1,−2), b=(2,1,−3). Cumulative differences are (1,−1,0); degree-2 difference is 0 and degree-3 difference is 36. The last number is 3 times the content-degree-2 difference, and the corresponding T3 eigenvalues are 4 and −8.

## Source n=80 example

For Kemp's pair Y₂,Y′₂ in equations (4.16)–(4.17), both sums are exactly 80. The λ−μ cumulative differences are

`(1,−2,1,2,0,−2,−2,−1,−1,0,1,2,1,0,−1,0)`.

Their nonzero signs have five changes. The source writes the reverse comparison in (4.20), consistently with its examples in §2; this is not an error. After common padding to 16 rows, C=0:

* Δ₀=Δ₁=…=Δ₆=0;
* Δ₇=38,102,400 and Δ₈=−152,409,600;
* content moments degrees 0,…,5 are `(80,0,3880,0,438664,0)` for each diagram;
* degree-6 content moments are 66,889,240 and 61,446,040, with difference 5,443,200=Δ₇/7;
* cycle eigenvalues T₂,…,T₇ are `(0,720,0,−52416,0,872000)` and `(0,720,0,−52416,0,−4571200)`.

Thus the example attains the conjectured bound: s=5, cycles T₂ through T₆ are degenerate, and T₇ separates them. The other two source pairs (4.14)–(4.15) and (4.18)–(4.19) were also checked; each has five swaps, Δ₂ through Δ₆ zero, and Δ₇=33,868,800>0. Full moments and class eigenvalues are recorded in the JSON.

## Verified source issues and dismissed leads

**Confirmed missing constant in (5.23).** Source: PDF page 17, printed page 16, §5.1, second equality of (5.23). It displays `χ̂_Y(T₃)=⟨c²(Y)⟩+Ω¹₂(n)⟨c(Y)⟩`, omitting the empty-partition contribution present in (5.22). For λ=(2,1) of n=3, the content multiset is {0,1,−1}; hence c₁=0 and c₂=2. The two-dimensional standard representation has character −1 at either of the two 3-cycles, so its class-sum eigenvalue is 2(−1)/2=−1. The displayed expression would give 2 for every choice of Ω¹₂(3). The correct identity for the source's class-sum normalization is `χ̂_Y(T₃)=⟨c²(Y)⟩−n(n−1)/2`. This is a verified formula error. It does not damage the collision equivalence or (5.36), because the omitted term depends only on n.

**Confirmed terminology/index inconsistency, not a counterexample.** Definitions 3–4 call k* the "minimum number of cycle operators", while the subsequent equations use it as the largest cycle index in {T₂,…,T_k*}, a set containing k*−1 operators. For example, the n=6 sharp pair needs the two operators T₂,T₃ but has k*=3 under equations (3.6)–(3.8). Use the explicit index convention in any theorem statement and explain this counting shift once. The explicit inequalities are unchanged.

**Dismissed reversed-symbol lead.** Source equation (4.20) is the sign reverse of λ−μ, but §2 equations (2.2) and (2.3) also place the second-listed partition on the left of row comparisons. The swap count is independent of reversing every nonzero sign. No error is attributed.

**No additional normalization error established.** Equation (5.22) retains the empty-partition term, and the leading coefficient for the unweighted single-cycle class sum agrees with the direct small-n checks. No claim is made here about every displayed formula elsewhere in the paper.
