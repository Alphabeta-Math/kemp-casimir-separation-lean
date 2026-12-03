# Project

## VariationContraction: Proposition 1 (Variation contraction)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Proposition 1 (pp. 1–2):
“Let $a,b\in\mathbb R^d$ be weakly decreasing lists, and let $A_j,B_j$
be their prefix sums. Define
\[
 H(t)=\sum_i(a_i-t)_+-\sum_i(b_i-t)_+,
 \qquad s=\Sc\bigl((A_j-B_j)_{j=0}^d\bigr).
\]
Then $H$ has at most $s$ sign changes.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §2, Proposition 1, pp. 1–2, source label prop:variation; conventions: §1, p. 1. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=1)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint VariationContraction: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 2, Proposition 1, pp. 1–2, label prop:variation, with section 1 conventions, p. 1; https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=1. Read the complete local TeX and directly extracted all six PDF pages. Checked the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, plus the relevant proof-geometry, final-English-audit and checked sign-variation evidence in evidence/research/. The report identifies no statement defect affecting this exact result; its charge-normalization, cycle-index terminology and slide-transcription corrections concern other endpoints. The article statement remains authoritative, without portal substitution. Source access used local repository copies without independent live-URL retrieval; no local source was inaccessible and no missing correction was identified. No material owner amendment in input.request affects this real-list endpoint. Fin d indexes article entries 1 through d by i+1, and Antitone retains weak decrease and ties. The filtered sums give exactly the first j entries, and List.ofFn enumerates every prefix j=0,...,d in order, including the zero prefix. H uses the actual positive-part sums, with Max.max x 0 as the positive part. Mathlib List.signVariations removes zero signs, compresses consecutive equal signs, and subtracts one from the remaining length with natural truncated subtraction; it therefore gives precisely the article convention, including zero for empty and all-zero lists. Quantifying over every finite strictly increasing sample list and bounding the sign variations of its H-values expresses exactly the article alternating-sample bound: each sign block provides one alternating representative, and every alternating sample is itself an allowed sample list. Zero-valued samples are allowed and ignored by the count. Empty lists and singleton samples are included. All real entries and d=0 are retained; no equal-sum, distinctness, nonnegativity or strict-decrease assumption is added. Only the selected endpoint and its definitions are translated, without maximizing-index or other proof steps. The exact type elaborated successfully in Check.lean under the internal ID VariationContraction using specific existing compiled Mathlib modules through the required shared compilation slot, with the 180-second compiler timeout starting after slot acquisition; Check.log records exit-success output. The diagnostic declaration only packages the proposition for elaboration and supplies no theorem proof. No prerequisites were added. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem VariationContraction : ∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - t) (0 : Real))
  let s : Nat :=
    List.signVariations (List.ofFn (fun j : Fin (d + 1) => A j - B j))
  ∀ (samples : List Real),
    List.Pairwise (fun x y : Real => x < y) samples →
    List.signVariations (List.map H samples) ≤ s
```

Immediate internal dependencies: PrefixEnvelopeIdentity, OppositeSamplesMaximizerOrdering.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/VariationContraction.json), [proof](Proofs/VariationContraction.lean), [compilation evidence](evidence/VariationContraction-compile.json).

## PrefixEnvelopeIdentity: Prefix envelopes (unnumbered identity)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Standing hypotheses and definition of H (Proposition 1, pp. 1–2):
“Let $a,b\in\mathbb R^d$ be weakly decreasing lists, and let $A_j,B_j$
be their prefix sums. Define
\[
 H(t)=\sum_i(a_i-t)_+-\sum_i(b_i-t)_+,
 \qquad s=\Sc\bigl((A_j-B_j)_{j=0}^d\bigr).
\]”

Unnumbered identity (p. 2):
“\textbf{1. Prefix envelopes.} Since the positive terms of the decreasing
list $(a_i-t)_i$ form a prefix,
\[
 F_a(t):=\sum_i(a_i-t)_+=\max_{0\leq j\leq d}(A_j-jt).
\]
The same identity holds for $b$.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §2, proof of Proposition 1, step 1 “Prefix envelopes,” p. 2; hypotheses: pp. 1–2. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=2; Article endpoint: §2, proof of Proposition 1, step 1, “Prefix envelopes,” p. 2, with §1 conventions and Proposition 1 standing hypotheses. Read the local six-page PDF, complete TeX, source-status-and-corrections.txt at input.defectReport, and relevant research audits. The report identifies no defect in this identity; no correction or portal substitution is needed. The two conjuncts retain the identities for both weakly decreasing lists of common length d. Fin d indexes article entries 1 through d by i+1; filtering Fin.val i < Fin.val j gives exactly the first j entries. Fin (d+1) includes every prefix j=0,...,d, so Finset.sup' is the nonempty finite maximum, including d=0. Max.max x 0 is the article positive part; Antitone means weak decrease, allowing ties. No equal-sum, distinctness, positivity, or nonempty-list hypothesis is added. H and s are contextual definitions unused in this identity. No material owner amendment affects this endpoint, and no source-access limitation or missing correction was encountered. The exact type was successfully elaborated as PrefixEnvelopeIdentity using existing compiled Mathlib and the required shared compilation slot; this checks the translation, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem PrefixEnvelopeIdentity : ∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → ∀ (t : Real),
  (Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - t) (0 : Real)) =
    Finset.sup' (Finset.univ : Finset (Fin (d + 1))) Finset.univ_nonempty
      (fun j : Fin (d + 1) =>
        Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
        (Fin.val j : Real) * t)) ∧
  (Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - t) (0 : Real)) =
    Finset.sup' (Finset.univ : Finset (Fin (d + 1))) Finset.univ_nonempty
      (fun j : Fin (d + 1) =>
        Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b -
        (Fin.val j : Real) * t))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/PrefixEnvelopeIdentity.json), [proof](Proofs/PrefixEnvelopeIdentity.lean), [compilation evidence](evidence/PrefixEnvelopeIdentity-compile.json).

## OppositeSamplesMaximizerOrdering: Two opposite samples (unnumbered maximizing-index result)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Standing hypotheses and definition of H (Proposition 1, pp. 1–2):
“Let $a,b\in\mathbb R^d$ be weakly decreasing lists, and let $A_j,B_j$
be their prefix sums. Define
\[
 H(t)=\sum_i(a_i-t)_+-\sum_i(b_i-t)_+,
 \qquad s=\Sc\bigl((A_j-B_j)_{j=0}^d\bigr).
\]”

Definition of the prefix envelopes (p. 2):
“\textbf{1. Prefix envelopes.} Since the positive terms of the decreasing
list $(a_i-t)_i$ form a prefix,
\[
 F_a(t):=\sum_i(a_i-t)_+=\max_{0\leq j\leq d}(A_j-jt).
\]
The same identity holds for $b$.”

Unnumbered maximizing-index result (p. 2):
“\textbf{2. Two opposite samples.} Suppose $t>u$ and $H(t)>0>H(u)$.
Choose a maximizing prefix $j$ for $F_a(t)$ and a maximizing prefix $k$
for $F_b(u)$. Comparing each chosen prefix with the same prefix on the
other side gives $A_j-B_j>0$ and $A_k-B_k<0$. Comparing with the other
chosen prefix gives
\[
 (j-k)t<A_j-B_k<(j-k)u.
\]
Consequently $(j-k)(t-u)<0$ and $j<k$. When
$H(t)<0<H(u)$, interchange $a$ and $b$ to obtain the same index inequality.
These deductions hold for every choice of maximizer; ties cause no issue.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §2, proof of Proposition 1, step 2 “Two opposite samples,” p. 2; definitions in step 1 and Proposition 1. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=2; selected article endpoint OppositeSamplesMaximizerOrdering: section 2, proof of Proposition 1, step 2, “Two opposite samples,” p. 2, with the section 1 prefix and positive-part conventions and Proposition 1 standing hypotheses. Read the complete local TeX and six-page PDF text; direct extraction from the PDF exactly matches the complete local text. Checked paper/source-status-and-corrections.txt, the local counterpart of input.defectReport, and relevant evidence/research source audits and prefix-envelope support. The defect report identifies no statement defect in this result; its corrections concerning Kemp’s third-cycle normalization, cycle-index terminology, and slide transcription do not affect this endpoint. Use the article without portal substitution. No inaccessible source or missing correction was encountered for this endpoint. No material owner amendment in input.request affects this real-list statement. The type retains arbitrary common length d, both weak-decrease hypotheses, u < t, both strict opposite-sign orientations, and every maximizing-prefix choice, including ties. Fin d represents article entries 1 through d by i+1; Fin (d+1) represents all prefix lengths 0 through d. The filtered sums define precisely A and B, including their zero prefixes. F_a and F_b are the actual positive-part sums, and H is their difference. By the existing PrefixEnvelopeIdentity endpoint, the displayed equalities with F_a or F_b express exactly the chosen maximizing-prefix condition. In the reversed-sign case the maximizing sides are exchanged, so the prefix-difference signs reverse while j < k remains the conclusion. The conclusions retain the corresponding strict prefix-difference signs and index ordering; the intermediate comparison inequalities and product calculation are proof steps and are not translated. No equal-sum, distinctness, strict-decrease, positivity, or nonempty-list hypothesis is added. The contextual sign-change count s is unused in this endpoint. The exact type successfully elaborated as OppositeSamplesMaximizerOrdering in Check.lean using specific compiled Mathlib modules and the required shared compilation-slot command, with timeout beginning after slot acquisition (exit 0; Check.log). This is a statement elaboration check, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem OppositeSamplesMaximizerOrdering : ∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let F_a : Real → Real := fun x =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - x) (0 : Real))
  let F_b : Real → Real := fun x =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - x) (0 : Real))
  let H : Real → Real := fun x => F_a x - F_b x
  ∀ (t u : Real), u < t → ∀ (j k : Fin (d + 1)),
    (0 < H t → H u < 0 →
      A j - (Fin.val j : Real) * t = F_a t →
      B k - (Fin.val k : Real) * u = F_b u →
      0 < A j - B j ∧ A k - B k < 0 ∧ j < k) ∧
    (H t < 0 → 0 < H u →
      B j - (Fin.val j : Real) * t = F_b t →
      A k - (Fin.val k : Real) * u = F_a u →
      A j - B j < 0 ∧ 0 < A k - B k ∧ j < k)
```

Immediate internal dependencies: PrefixEnvelopeIdentity.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/OppositeSamplesMaximizerOrdering.json), [proof](Proofs/OppositeSamplesMaximizerOrdering.lean), [compilation evidence](evidence/OppositeSamplesMaximizerOrdering-compile.json).

## MomentSeparation: Theorem 2 (Moment separation)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Theorem 2 (p. 2):
“Let $a,b\in\mathbb R^d$ be distinct weakly decreasing lists of equal sum.
Put $s=\Sc((A_j-B_j)_{j=0}^d)$. There is an integer $m$ such that
\[
 2\leq m\leq s+2,\qquad \pwr{m}{a}\ne\pwr{m}{b}.
\]”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §3, Theorem 2, p. 2, source label thm:moments; conventions: §1, p. 1. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint MomentSeparation: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 3, Theorem 2, printed/PDF p. 2, label thm:moments, with section 1 conventions on p. 1. Source: https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=2. Read the complete local six-page PDF and TeX, the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, and the relevant independent proof-geometry, final-English-audit, bounded-testing and checked-support reports in evidence/research/. The local PDF and TeX hashes match the final English source freeze. The defect report identifies no statement defect affecting this exact theorem. Its corrections to Kemp's low-degree character expansion, cycle-index terminology, and slide transcription concern other endpoints. The final English audit accepts Theorem 2 including weak decrease and repeated entries. No missing correction was identified. Local selected sources were accessible; the live GitHub URLs were not independently retrieved. The article remains authoritative; no portal substitution is used. No material owner clarification or amendment in input.request changes this real-list endpoint. The owner convention concerning actual cycle-class charges applies to the final character endpoint, not an additional hypothesis or conclusion here.

Fin d represents the d ordered real entries, with Lean index i corresponding to source entry i+1. Antitone a and Antitone b preserve weak decrease, including ties. Function inequality preserves distinctness, and the equality of the two full finite sums preserves equal total sum. The filtered sums define exactly the first j entries for every j=0,...,d; List.ofFn enumerates all these prefix differences in order, including both endpoints. Mathlib List.signVariations maps to signs, deletes zeros, compresses consecutive equal signs, and subtracts one using natural truncated subtraction. It therefore implements exactly the article's sign-change convention, including zero for empty and all-zero lists. P is the article's power sum with natural exponents, so its zeroth moment is d. The existential natural m with 2<=m is equivalent to the article's integer m with 2<=m, since every such integer is a natural number and powers here are nonnegative integer powers. The conclusion retains both inclusive bounds and inequality of the two degree-m power sums. Arbitrary real entries, negative entries, ties and all finite dimensions are retained; no nonnegativity, strict decrease, extra dimension bound, translation assumption or moment-agreement hypothesis is added. No individual proof steps are translated.

The exact proposition elaborated successfully under the internal declaration name MomentSeparation in Check.lean (exit 0, Check.log), importing specific existing compiled Mathlib modules through the required shared compilation slot, with the 180-second compiler timeout starting after slot acquisition. No compiled project prerequisite module was available; no upstream library was rebuilt and no prerequisites were added. The diagnostic definition only checks the proposition's elaboration and supplies no proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem MomentSeparation : ∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat :=
    List.signVariations (List.ofFn (fun j : Fin (d + 1) => A j - B j))
  ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m
```

Immediate internal dependencies: VariationContraction, PrefixEnvelopeIdentity, SeparatingPolynomialForHingeDifference, HingeMomentIntegralIdentity, RealBinomialTheorem.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/MomentSeparation.json), [proof](Proofs/MomentSeparation.lean), [compilation evidence](evidence/MomentSeparation-compile.json).

## SeparatingPolynomialForHingeDifference: A separating polynomial, including zero plateaus (unnumbered result)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Standing list hypotheses (Theorem 2, p. 2):
“Let $a,b\in\mathbb R^d$ be distinct weakly decreasing lists of equal sum.
Put $s=\Sc((A_j-B_j)_{j=0}^d)$.”

Definition of H (Proposition 1, pp. 1–2):
“Let $a,b\in\mathbb R^d$ be weakly decreasing lists, and let $A_j,B_j$
be their prefix sums. Define
\[
 H(t)=\sum_i(a_i-t)_+-\sum_i(b_i-t)_+,
 \qquad s=\Sc\bigl((A_j-B_j)_{j=0}^d\bigr).
\]”

Definition of the prefix envelopes (p. 2):
“\textbf{1. Prefix envelopes.} Since the positive terms of the decreasing
list $(a_i-t)_i$ form a prefix,
\[
 F_a(t):=\sum_i(a_i-t)_+=\max_{0\leq j\leq d}(A_j-jt).
\]
The same identity holds for $b$.”

Local translation setup and definition of M (p. 2):
“\textbf{1. Translation.} Suppose all moments of degrees $2,\ldots,s+2$
agree. The moments of degrees zero and one agree by hypothesis. The binomial
theorem shows that a common translation preserves agreement through degree
$s+2$. Translate to make all entries nonnegative. Prefix differences and
their sign changes are unchanged. Write $M$ for the largest translated entry.”

Nonzero, continuous, piecewise affine, compactly supported hinge difference (p. 2):
“\textbf{2. A nonzero compactly supported function.} Use the function $H$
of Proposition~\ref{prop:variation}. It is continuous and piecewise affine,
with finitely many breakpoints among the entries. Equal lengths and equal
sums give $H(t)=0$ for $t\leq0$; nonnegative entries give $H(t)=0$ for $t\geq M$.
It is not identically zero. Indeed, for $1\leq j\leq d$,
\[
 A_j\leq F_a(t)+jt\quad\hbox{for every }t,
 \qquad A_j=F_a(a_j)+ja_j.
\]
If $F_a=F_b$, substituting $t=b_j$ into the inequality gives $A_j\leq B_j$;
interchanging the lists gives equality. All prefix sums, hence all entries,
would agree, a contradiction. In particular $M>0$.”

Unnumbered polynomial separation result (pp. 2–3):
“\textbf{3. A separating polynomial, including zero plateaus.}
The nonzero set of a continuous piecewise affine function with finitely many
pieces has finitely many interval components. Order these components and
compress consecutive equal signs. Let $c$ be the number of remaining sign
changes. Proposition~\ref{prop:variation} gives $c\leq s$. In the closed
zero gap at each change choose a point $z_\ell$; a gap may be a singleton
or a nontrivial interval. These points are strictly ordered. Choose the
overall sign of
\[
 q(t)=\pm\prod_{\ell=1}^{c}(t-z_\ell)
\]
so that $q$ agrees with the sign of $H$ on its first nonzero component.
Its sign then agrees on every such component. Thus $qH\geq0$ everywhere,
and $qH>0$ wherever $H\ne0$. The empty product handles $c=0$. Continuity
and nonvanishing imply
\[
 \int_0^M q(t)H(t)\,dt>0.
\]”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §3, proof of Theorem 2, steps 1–3, pp. 2–3; polynomial and positivity assertion: step 3, pp. 2–3. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint SeparatingPolynomialForHingeDifference: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 3, proof of Theorem 2, step 3, pp. 2–3, with the standing hypotheses and translated setup in steps 1–2 and section 1 conventions. Source: https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=2. Read the complete local TeX, directly extracted all six local PDF pages, and checked the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, together with the relevant proof-geometry and final-English-audit evidence. PDF and TeX hashes match the retained English source freeze. The defect report identifies no statement defect affecting this separating-polynomial endpoint; its charge-normalization, cycle-index terminology and slide-transcription corrections concern other results. The article remains authoritative; no portal substitution or missing correction is required. Sources were read from local repository copies; live GitHub URLs were not independently retrieved. No local source needed for this endpoint was inaccessible. No material owner amendment in input.request applies to this endpoint.

Here a and b denote the lists after the article's common translation. The type preserves common finite length, both weak-decrease hypotheses including ties, distinctness, equal sums, nonnegative translated entries, and the local assumption of agreement of moments of degrees 2 through s+2. The upper-bound and attainment conditions specify M as the largest entry of the two lists; M>0, continuity, finite piecewise affinity, compact support and nonvanishing of H follow from these concrete list hypotheses and are not added assumptions. Fin d indexes source entries 1 through d by i+1. Filtered sums and List.ofFn give every prefix j=0,...,d in order. List.signVariations implements zero-omitting sign changes with zero for empty or all-zero lists. P uses natural powers, including P_0=d; Max.max x 0 is exactly the positive part. H is the actual difference of the two finite hinge sums.

The existential conclusion retains the displayed signed-product polynomial: c is its degree, c≤s, z lists strictly ordered zeros of H, and ε is exactly 1 or -1. Finset.prod over Fin 0 is 1, so c=0 gives the required constant sign polynomial. No isolated-zero or no-plateau assumption is imposed. Polynomial.eval t q gives q(t); the two pointwise conclusions range over all real t and retain both nonnegativity everywhere and strict positivity wherever H is nonzero. The final conclusion is the strict integral inequality on [0,M]. Mathlib's volume interval integral agrees here with the classical integral because the integrand is continuous. The component enumeration, choice argument and other individual proof steps are not separately translated. The exact type elaborated as SeparatingPolynomialForHingeDifference in Check.lean using specific compiled Mathlib modules through the required shared compilation-slot command, with the 180-second compiler timeout placed after slot acquisition; Check.log records success. This is a statement-elaboration check, not a proof of the theorem. No prerequisites were added. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem SeparatingPolynomialForHingeDifference : ∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b))
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (b i - t) (0 : Real))
  ∀ (M : Real),
    (∀ i : Fin d, (0 : Real) ≤ a i ∧ (0 : Real) ≤ b i) →
    (∀ i : Fin d, a i ≤ M ∧ b i ≤ M) →
    (∃ i : Fin d, a i = M ∨ b i = M) →
    (∀ m : Nat, 2 ≤ m → m ≤ s + 2 → P a m = P b m) →
    ∃ (c : Nat) (z : Fin c → Real) (ε : Real) (q : Polynomial Real),
      c ≤ s ∧
      StrictMono z ∧
      (∀ i : Fin c, H (z i) = (0 : Real)) ∧
      (ε = (1 : Real) ∨ ε = (-1 : Real)) ∧
      q = Polynomial.C ε *
        Finset.prod (Finset.univ : Finset (Fin c))
          (fun i : Fin c => (Polynomial.X : Polynomial Real) - Polynomial.C (z i)) ∧
      Polynomial.natDegree q = c ∧
      (∀ t : Real, (0 : Real) ≤ Polynomial.eval t q * H t) ∧
      (∀ t : Real, H t ≠ (0 : Real) →
        (0 : Real) < Polynomial.eval t q * H t) ∧
      (0 : Real) < intervalIntegral
        (fun t : Real => Polynomial.eval t q * H t)
        (0 : Real) M MeasureTheory.volume
```

Immediate internal dependencies: VariationContraction, PrefixEnvelopeIdentity, ContinuousNonnegativeZeroIntegral.

Existing repository dependencies: none.

Immediate external dependencies: MathlibNonnegativeIntervalIntegral, MathlibSignedRootProductDegree (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SeparatingPolynomialForHingeDifference.json), [proof](Proofs/SeparatingPolynomialForHingeDifference.lean), [compilation evidence](evidence/SeparatingPolynomialForHingeDifference-compile.json).

## HingeMomentIntegralIdentity: Moment identity (unnumbered integral result)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Standing list hypotheses (Theorem 2, p. 2):
“Let $a,b\in\mathbb R^d$ be distinct weakly decreasing lists of equal sum.
Put $s=\Sc((A_j-B_j)_{j=0}^d)$.”

Definition of H (Proposition 1, pp. 1–2):
“Let $a,b\in\mathbb R^d$ be weakly decreasing lists, and let $A_j,B_j$
be their prefix sums. Define
\[
 H(t)=\sum_i(a_i-t)_+-\sum_i(b_i-t)_+,
 \qquad s=\Sc\bigl((A_j-B_j)_{j=0}^d\bigr).
\]”

Local translation setup, moment-agreement assumption, and definition of M (p. 2):
“\textbf{1. Translation.} Suppose all moments of degrees $2,\ldots,s+2$
agree. The moments of degrees zero and one agree by hypothesis. The binomial
theorem shows that a common translation preserves agreement through degree
$s+2$. Translate to make all entries nonnegative. Prefix differences and
their sign changes are unchanged. Write $M$ for the largest translated entry.”

Unnumbered integral identity and finite-sum version (p. 3):
“\textbf{4. Moment identity.} For $0\leq x\leq M$ and integer $r\geq0$,
\[
 \int_0^M t^r(x-t)_+\,dt
 =\int_0^x(xt^r-t^{r+1})\,dt
 =\frac{x^{r+2}}{(r+1)(r+2)}.
\]
Finite summation gives
\[
 \int_0^M t^rH(t)\,dt
 =\frac{\pwr{r+2}{a}-\pwr{r+2}{b}}{(r+1)(r+2)}=0
 \quad(0\leq r\leq s).
\]”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §3, proof of Theorem 2, step 4 “Moment identity,” p. 3; local setup: steps 1–2, p. 2. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §3, proof of Theorem 2, step 4 “Moment identity,” p. 3, with the standing hypotheses and translated setup on p. 2 and conventions in §1. Source: https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=3. Read the local six-page PDF and complete TeX, the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, and the relevant retained research proofs, receipts, and audits. The defect report identifies no statement defect affecting this exact integral result; its character-normalization and cycle-index corrections concern other endpoints. No portal substitution, missing correction, or source-access limitation affects this translation. No material owner amendment applies to this endpoint. The first conjunct states the scalar positive-part integral identity for every natural r, including zero. The second states the finite-sum identity and vanishing conclusion under every standing list hypothesis: common finite length, weak decrease, distinctness, equal sums, nonnegative translated entries, and agreement of degrees 2 through s+2. Here a and b denote the lists after the article’s common translation. Fin d represents article indices 1 through d; the filtered sums give prefixes j=0,...,d, ordered by List.ofFn. List.signVariations deletes zeros before counting adjacent sign changes, with value zero for an empty nonzero list. P and H are exactly the article’s power sums and hinge difference. The upper-bound and attainment hypotheses characterize M as the largest translated entry. Natural exponents preserve P_0=d and make r nonnegative; the denominator uses real casts of the positive integers r+1 and r+2. The two concluding equalities express the displayed chain integral = quotient = 0 for 0≤r≤s. The intervening integral over [0,x] is a calculation in the proof and is not separately translated. Mathlib’s volume interval integral agrees with the classical integral here because the integrands are continuous. The complete type elaborated successfully as HingeMomentIntegralIdentity in Check.lean through the required shared compilation slot, using existing compiled Mathlib outputs and specific imports. This is a type check, not a theorem proof. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem HingeMomentIntegralIdentity : (∀ (M x : Real) (r : Nat),
  (0 : Real) ≤ x → x ≤ M →
  intervalIntegral (fun t : Real => t ^ r * Max.max (x - t) (0 : Real))
      (0 : Real) M MeasureTheory.volume =
    x ^ (r + 2) / ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real)))) ∧
(∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b))
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (b i - t) (0 : Real))
  ∀ (M : Real),
    (∀ i : Fin d, (0 : Real) ≤ a i ∧ (0 : Real) ≤ b i) →
    (∀ i : Fin d, a i ≤ M ∧ b i ≤ M) →
    (∃ i : Fin d, a i = M ∨ b i = M) →
    (∀ m : Nat, 2 ≤ m → m ≤ s + 2 → P a m = P b m) →
    ∀ r : Nat, r ≤ s →
      intervalIntegral (fun t : Real => t ^ r * H t)
          (0 : Real) M MeasureTheory.volume =
        (P a (r + 2) - P b (r + 2)) /
          ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real))) ∧
      (P a (r + 2) - P b (r + 2)) /
          ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real))) = (0 : Real))
```

Immediate internal dependencies: UnitIntervalPowerIntegral.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPowerIntegral (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/HingeMomentIntegralIdentity.json), [proof](Proofs/HingeMomentIntegralIdentity.lean), [compilation evidence](evidence/HingeMomentIntegralIdentity-compile.json).

## FrobeniusSingleCycleFormula: Classical Frobenius single-cycle formula (1)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Partition, shifted-row, class-sum, Specht-representation, falling-factorial, and rational-function conventions (p. 3):
“Let $\lambda\vdash n$, pad its rows to a common length $d$, and put
$a_i=\lambda_i-i$. For $2\leq k\leq n$ let
\[
 T_k=\sum_{\substack{\sigma\in S_n\\
              \sigma\text{ has one }k\text{-cycle and }n-k\text{ fixed points}}}\sigma,
 \qquad
 t_k(\lambda)=\frac{1}{\dim S^\lambda}
                   \operatorname{Tr}_{S^\lambda}(T_k),
\]
where $S^\lambda$ is the complex Specht representation. This is the
class-sum eigenvalue, rather than the character of a single permutation.
The number of permutations in this class is $(n)_k/k$, where $(n)_k$ is
the falling factorial. Define the rational function
\[
 F_\lambda(z)=\prod_{i=1}^d\frac{z-a_i}{z+i}.
\]”

Equation (1), normalization, attribution, and formal-supplier boundary (p. 3):
“The classical Frobenius single-cycle formula is
\begin{equation}\label{eq:frob}
 t_k(\lambda)=-\frac1{k^2}[z^{-1}]
       (z)_k\frac{F_\lambda(z-k)}{F_\lambda(z)}.
\end{equation}
Here the coefficient is taken in the Laurent expansion at infinity.
For this exact convention, see Lassalle~\cite[\S\S2.5--3, Theorem~1,
and \S5]{lassalle}: Theorem~1 gives the coefficient as
\[
 -k(n)_k\chi^\lambda(k,1^{n-k})/\dim S^\lambda.
\]
Since $t_k(\lambda)=((n)_k/k)\chi^\lambda(k,1^{n-k})/\dim S^\lambda$,
this coefficient is $-k^2t_k(\lambda)$, giving \eqref{eq:frob}.
This is an established representation-theoretic input, not an assumption
of the new moment theorem. Its connection to the chosen Lean character
definitions must itself be formally proved or supplied by a verified Lean theorem.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §4, equation (1), p. 3, source label eq:frob; class-sum normalization and attribution to Lassalle [2] on the same page. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 4, equation (1), printed/PDF p. 3, source label eq:frob, including the immediately preceding partition, padding, class-sum, Specht, falling-factorial and F_lambda conventions. URL: https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=3. Read the full local six-page PDF using PyMuPDF, the full accompanying TeX, the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, and the relevant character-bridge, alternant-route and final English-audit reports in evidence/research/. The defect report identifies no statement defect in this exact result. Its correction to Kemp (5.23), cycle-index terminology clarification and slide transcription correction do not replace equation (1); the final English audit confirms the displayed -1/k^2 normalization and records the explanatory wording correction already incorporated in the current TeX and PDF. No missing correction was encountered for this endpoint. Local selected sources were accessible; live GitHub URLs and Lassalle were not independently retrieved in this translation pass. The article remains authoritative; no portal substitution or owner amendment applies. input.request requires actual Specht class-sum charges, consistently with the article, and introduces no amended hypothesis or conclusion here. Nat.Partition n represents lambda partitioning n. The colLen bound is exactly the condition that d admits all rows; rowLen provides zero padding. A Fin d index i represents article index i+1, and a is formed by subtraction in Complex, retaining negative shifted rows without natural-number truncation. The finite filter uses Mathlib cycleType, which omits fixed points: cycleType sigma = {k}, with 2 <= k <= n on Fin n, means exactly one nontrivial k-cycle and n-k fixed points. T is the action of the actual article group-algebra class sum, each permutation once, under FDRep.rho of TauCeti.spechtModuleℂ lam. Its LinearMap.trace divided by its complex dimension is exactly t_k(lambda), with no free charge parameter, assumed bridge or representative-character normalization. LaurentSeries Complex is taken in the formal coordinate w=z^(-1). Thus HahnSeries.single (-1) 1 is z=w^(-1), HahnSeries.C embeds constants, and HahnSeries.coeff at exponent 1 is exactly the article coefficient [z^(-1)] at infinity. F is the finite product (x-a_i)/(x+i), evaluated in this Laurent-series field at z and z-k. The product over Finset.range k is the falling factorial z(z-1)...(z-k+1), not a rising factorial. All arithmetic and the coefficient are over Complex, matching the actual representation trace; this scalar extension does not impose an analytic convergence convention. No proof-step identities or extra hypotheses are added. The exact type elaborated successfully under the internal ID FrobeniusSingleCycleFormula in Check.lean, using the supplied compiled TauCeti modules and Mathlib.RingTheory.LaurentSeries through the specified shared compilation-slot command with a 180-second timeout starting after slot acquisition (exit 0; Check.log). No compiled project prerequisite module was available, and no upstream library was rebuilt. This was a proposition-definition/elaboration check only, not a proof or axiom-backed assertion of the theorem. The existing compiled Frobenius-expansion and Specht infrastructure do not themselves supply this complete Laurent coefficient identity; its proof remains the obligation of this existing endpoint. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem FrobeniusSingleCycleFormula : ∀ (n : Nat) (lam : Nat.Partition n) (d : Nat),
  YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ d →
  ∀ (k : Nat), 2 ≤ k → k ≤ n →
  let S := TauCeti.spechtModuleℂ lam
  let cycleClass : Finset (Equiv.Perm (Fin n)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin n) =>
        Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  let t : Complex :=
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  let a : Fin d → Complex := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Complex) -
      ((Fin.val i + 1 : Nat) : Complex)
  let z : LaurentSeries Complex := HahnSeries.single (-1 : Int) (1 : Complex)
  let F : LaurentSeries Complex → LaurentSeries Complex := fun x =>
    Finset.prod (Finset.univ : Finset (Fin d))
      (fun i => (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((Fin.val i + 1 : Nat) : Complex)))
  t = -((1 : Complex) / (k : Complex) ^ 2) *
    HahnSeries.coeff
      ((Finset.prod (Finset.range k)
          (fun h => z - HahnSeries.C (h : Complex))) *
        F (z - HahnSeries.C (k : Complex)) / F z)
      (1 : Int)
```

Immediate internal dependencies: FiniteRankSchurBialternant.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiFrobeniusExpansion, TauCetiAlternantCoefficient, TauCetiComplexSpecht, TauCetiComplexCharacter, TauCetiComplexDimension, TauCetiComplexSimple, TauCetiCharacterAtClass, TauCetiCharacterDimension, TauCetiPositiveDimension, TauCetiSchurBialternant, MathlibSingleCycleClassCard, TauCetiClassPartitionParts, TauCetiStrictBetaNumbers, TauCetiBetaRecovery-35731eaec8ae, TauCetiBetaSortingUniqueness, TauCetiInjectiveAlternantCoefficient, TauCetiSchurVanishing, MathlibFinitePowerCoefficient, MathlibGuardedMonomialCoefficient, MathlibMultinomialFactorialSpecification, TauCetiAlternantLeibnizExpansion, TauCetiBetaNumberTotal, MathlibMonicEvaluationDeterminant, MathlibVandermondeDeterminant, MathlibFallingFactorialEvaluation, MathlibLagrangeNodalInterpolation (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FrobeniusSingleCycleFormula.json), [proof](Proofs/FrobeniusSingleCycleFormula.lean), [compilation evidence](evidence/FrobeniusSingleCycleFormula-compile.json).

## FirstDifferingChargeEqualsFirstDifferingShiftedMoment: Proposition 3 (First differing charge equals first differing shifted moment)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Moment notation (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Actual class-sum eigenvalue conventions (§4, p. 3):
“Let $\lambda\vdash n$, pad its rows to a common length $d$, and put
$a_i=\lambda_i-i$. For $2\leq k\leq n$ let
\[
 T_k=\sum_{\substack{\sigma\in S_n\\
              \sigma\text{ has one }k\text{-cycle and }n-k\text{ fixed points}}}\sigma,
 \qquad
 t_k(\lambda)=\frac{1}{\dim S^\lambda}
                   \operatorname{Tr}_{S^\lambda}(T_k),
\]
where $S^\lambda$ is the complex Specht representation. This is the
class-sum eigenvalue, rather than the character of a single permutation.
The number of permutations in this class is $(n)_k/k$, where $(n)_k$ is
the falling factorial. Define the rational function
\[
 F_\lambda(z)=\prod_{i=1}^d\frac{z-a_i}{z+i}.
\]”

Proposition 3 (p. 3):
“Let $\lambda,\mu\vdash n$ have rows padded to length $d$, and set
$a_i=\lambda_i-i$, $b_i=\mu_i-i$. Suppose $2\leq m\leq n$,
$\pwr{r}{a}=\pwr{r}{b}$ for $0\leq r<m$, and
$\pwr{m}{a}\ne\pwr{m}{b}$. Then
\[
 t_k(\lambda)=t_k(\mu)\quad(2\leq k<m),\qquad
 t_m(\lambda)-t_m(\mu)
       =\frac{\pwr{m}{a}-\pwr{m}{b}}m\ne0.
\]”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §4, Proposition 3, p. 3, source label prop:bridge; formal-series convention in its proof: p. 4. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 4, Proposition 3, printed/PDF p. 3, source label prop:bridge, with the moment conventions in section 1 and the actual class-sum/Specht conventions immediately preceding the proposition. Source: https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=3. Read the complete local TeX and all six PDF pages, the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, and the relevant character-bridge, final-English-audit and alternant-route research reports. The defect report identifies no statement defect in this exact proposition. Kemp's erroneous illustrative (5.23), the cycle-index terminology ambiguity and the slide transcription typo do not change Proposition 3. The explanatory class-size wording correction recorded in the final English audit is already present in the local TeX and PDF; it changes no proposition statement. No missing correction was identified. The local sources were accessible; the live GitHub URLs and external original papers were not independently retrieved in this translation pass. The article remains authoritative; there is no portal substitution. No material owner amendment or request ID applies to this endpoint. The owner's input.request explicitly requires actual cycle-sum eigenvalues and forbids assuming the character-moment bridge; the translation obeys those conventions without attributing a defect to the article.

Nat.Partition n retains the two partitions of the same n. The two colLen bounds say precisely that their rows fit into the common padded length d, without requiring d to be minimal. YoungDiagram.rowLen supplies zero-padded rows. Fin d index i represents article index i+1. Subtraction takes place in Real, preserving negative shifted rows. P is the finite real power sum for every natural degree, including P_0=d; quantification over r<m includes degree zero and degree one. Natural m and k represent every integer index in the stated nonnegative ranges. All hypotheses 2<=m<=n, equality of every lower moment, and inequality of the m-th moment are retained. No separate distinctness, first-moment, or ordering hypothesis is added.

For each partition nu, S is the actual complex Specht representation TauCeti.spechtModuleℂ nu. Mathlib's cycleType omits fixed points, so cycleType sigma={k}, in the asserted range 2<=k<=n, means one k-cycle and n-k fixed points. The filter includes each such permutation exactly once. T is the action of its class sum, using FDRep.ρ, and t is its trace divided by the complex dimension, exactly the article normalization. It is not an unconstrained charge parameter or the character of a single representative. The universal conclusion retains all 2<=k<m; m<=n makes these available cycle indices. The m-th difference is the real moment difference divided by m, embedded by Complex.ofReal into the field of the Specht trace. This scalar embedding preserves the article real-moment conventions. Equality to that quotient together with a nonzero charge difference expresses the full displayed equality-and-nonvanishing chain. No Laurent-series proof steps, F-ratio calculation, or bridge assumption are translated.

The exact type elaborated successfully under the internal ID FirstDifferingChargeEqualsFirstDifferingShiftedMoment in Check.lean through the required shared compilation-slot command, with a 180-second compiler timeout beginning after slot acquisition; Check.log records exit-success output. The check used specific compiled Specht.Complex, BetaNumbers and Mathlib permutation-cycle modules from the existing Lake environment. No compiled project prerequisite directory was available, and no upstream build was run. This was only a proposition-definition/elaboration check, not a proof of the theorem. No prerequisite IDs or proof-plan items were added. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem FirstDifferingChargeEqualsFirstDifferingShiftedMoment : ∀ (n : Nat) (lam mu : Nat.Partition n) (d : Nat),
  YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ d →
  YoungDiagram.colLen (YoungDiagram.ofPartition mu) 0 ≤ d →
  let a : Fin d → Real := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
      ((Fin.val i + 1 : Nat) : Real)
  let b : Fin d → Real := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real) -
      ((Fin.val i + 1 : Nat) : Real)
  let P : (Fin d → Real) → Nat → Real := fun v r =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i => v i ^ r)
  let t : Nat.Partition n → Nat → Complex := fun nu k =>
    let S := TauCeti.spechtModuleℂ nu
    let cycleClass : Finset (Equiv.Perm (Fin n)) :=
      Finset.filter
        (fun σ : Equiv.Perm (Fin n) =>
          Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
        (Finset.univ : Finset (Equiv.Perm (Fin n)))
    let T : Module.End Complex S :=
      Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  ∀ (m : Nat), 2 ≤ m → m ≤ n →
    (∀ (r : Nat), r < m → P a r = P b r) →
    P a m ≠ P b m →
    (∀ (k : Nat), 2 ≤ k → k < m → t lam k = t mu k) ∧
    t lam m - t mu m = Complex.ofReal ((P a m - P b m) / (m : Real)) ∧
    t lam m - t mu m ≠ (0 : Complex)
```

Immediate internal dependencies: FrobeniusSingleCycleFormula.

Existing repository dependencies: none.

Immediate external dependencies: MathlibBinomialExpansion, MathlibBinomialExpansion-a84dc5aa96fe, MathlibPowerSeriesDerivativeCoefficient, MathlibPowerSeriesInverseProductDerivative, MathlibLaurentPowerSeriesCoefficientConnection (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FirstDifferingChargeEqualsFirstDifferingShiftedMoment.json), [proof](Proofs/FirstDifferingChargeEqualsFirstDifferingShiftedMoment.lean), [compilation evidence](evidence/FirstDifferingChargeEqualsFirstDifferingShiftedMoment-compile.json).

## KempChargeSeparationBound: Theorem 4 (Kemp's charge-separation bound)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Sign-change and moment conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Actual class-sum eigenvalue conventions (§4, p. 3):
“Let $\lambda\vdash n$, pad its rows to a common length $d$, and put
$a_i=\lambda_i-i$. For $2\leq k\leq n$ let
\[
 T_k=\sum_{\substack{\sigma\in S_n\\
              \sigma\text{ has one }k\text{-cycle and }n-k\text{ fixed points}}}\sigma,
 \qquad
 t_k(\lambda)=\frac{1}{\dim S^\lambda}
                   \operatorname{Tr}_{S^\lambda}(T_k),
\]
where $S^\lambda$ is the complex Specht representation. This is the
class-sum eigenvalue, rather than the character of a single permutation.
The number of permutations in this class is $(n)_k/k$, where $(n)_k$ is
the falling factorial. Define the rational function
\[
 F_\lambda(z)=\prod_{i=1}^d\frac{z-a_i}{z+i}.
\]”

Theorem 4, including the k_deg consequence and finite-N assertion (p. 4):
“For any two distinct partitions $\lambda,\mu\vdash n$, let
\[
 s=\Sc\left(\left(\sum_{i=1}^j(\lambda_i-\mu_i)\right)_{j=0}^d\right),
 \qquad d=\max(\ell(\lambda),\ell(\mu)),
\]
using zero padding. Then some $k$ with $2\leq k\leq s+2$ and $k\leq n$
satisfies $t_k(\lambda)\ne t_k(\mu)$. In particular, when the charges
agree through index $k_{\rm deg}$ and differ next, $k_{\rm deg}\leq s+1$.
The result applies at every finite $N$ for which both partitions have at
most $N$ rows.”

Largest measured cycle-index convention (p. 4):
“The precise source target is Kemp~\cite[\S3, Conjecture~1, (3.7), and
Corollary~1, (3.8)]{kemp}. We use the largest measured cycle index as the
parameter: the set $T_2,\ldots,T_k$ contains $k-1$ operators. This avoids
the count/index terminology ambiguity in the original Definitions~3--4.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §5, Theorem 4, p. 4, source label thm:kemp; index convention immediately after its proof, p. 4. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint KempChargeSeparationBound: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 5, Theorem 4, printed/PDF p. 4, label thm:kemp, including its k_deg consequence, finite-N assertion, and the largest measured cycle-index convention immediately following its proof. Source: https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=4. The charge definitions are in section 4, p. 3, and sign-change conventions in section 1, p. 1.

Read the complete local TeX and directly extracted all six local PDF pages; their SHA256 hashes match evidence/research/english-source-freeze.json. Checked the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, and the relevant final-English-audit, character-bridge, proof-geometry, alternant-route and bounded-testing reports. No statement defect is reported for this exact theorem. The correction to Kemp (5.23), original count/index terminology ambiguity, and slide transcription typo do not replace Theorem 4. The final English audit accepts its complete statement; its explanatory class-size wording correction is already incorporated in the frozen local PDF and TeX. No missing correction was identified. Local selected sources were accessible; live GitHub URLs and the external original papers were not independently retrieved in this pass. The article remains authoritative, with no portal substitution. The owner's input.request requires actual cycle-sum eigenvalues and a complete final endpoint, and forbids assuming the character-moment bridge; these conventions agree with the article. No owner amendment or request ID changing the mathematical statement is supplied.

Nat.Partition n gives two partitions of the same n, and lam ≠ mu retains distinctness without imposing n>0 or any extra hypothesis. rows nu is the first-column length, exactly the number of nonzero rows. d is precisely the maximum of the two lengths. YoungDiagram.rowLen supplies zero padding. A Fin d index i corresponds to source row i+1. Both row lengths are cast to Real before subtraction, so negative differences are retained. The filtered finite sum is exactly the first j row differences. List.ofFn enumerates every j=0,...,d in order, including both zero endpoints. List.signVariations omits zeros and counts adjacent changes of sign, with zero for an empty or all-zero list.

For nu, S is the actual complex Specht representation TauCeti.spechtModuleℂ nu. Mathlib's permutation cycleType omits fixed points, so cycleType sigma = {k} for 2<=k<=n selects exactly one k-cycle and n-k fixed points. The finite filter includes each permutation once. Summing FDRep.ρ gives the action of the actual class sum T_k; its LinearMap.trace divided by the complex dimension is precisely the article charge t_k. There is no unconstrained charge parameter, assumed bridge, or representative-character normalization.

The local proposition bound names the conjunction of the two conclusions, not an additional hypothesis. Its first conjunct retains 2<=k<=s+2, k<=n and unequal charges. The second retains agreement for every cycle index 2 through k_deg, inequality at the next index, and k_deg<=s+1. The domain conditions 1<=k_deg and k_deg+1<=n express that this next charge is among the article's available indices 2,...,n; k_deg=1 includes an empty initial agreement range and separation at T_2. The final conjunction asserts bound unconditionally and, explicitly, for every natural finite N whenever both row counts are at most N. The latter repeats both conclusions, with no extra n<N assumption. All local lets only abbreviate statement data or conclusions; no individual proof steps, moment endpoint, or proof hypotheses are translated.

The exact type elaborated under the internal declaration name KempChargeSeparationBound in Check.lean (exit 0; Check.log), using the existing compiled Specht.Complex, BetaNumbers and specific Mathlib cycle, list and sign-variation modules. The required shared compilation-slot command used a 180-second compiler timeout after slot acquisition. No project prerequisite build directory was available, and no upstream build or new prerequisite was introduced. The diagnostic definition checks only proposition elaboration and is not a theorem proof. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem KempChargeSeparationBound : ∀ (n : Nat) (lam mu : Nat.Partition n), lam ≠ mu →
  let rows : Nat.Partition n → Nat := fun nu =>
    YoungDiagram.colLen (YoungDiagram.ofPartition nu) 0
  let d : Nat := Max.max (rows lam) (rows mu)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
        (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
          (Finset.univ : Finset (Fin d)))
        (fun i : Fin d =>
          (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
          (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real))))
  let t : Nat.Partition n → Nat → Complex := fun nu k =>
    let S := TauCeti.spechtModuleℂ nu
    let cycleClass : Finset (Equiv.Perm (Fin n)) :=
      Finset.filter
        (fun σ : Equiv.Perm (Fin n) =>
          Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
        (Finset.univ : Finset (Equiv.Perm (Fin n)))
    let T : Module.End Complex S :=
      Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  let bound : Prop :=
    (∃ k : Nat, 2 ≤ k ∧ k ≤ s + 2 ∧ k ≤ n ∧ t lam k ≠ t mu k) ∧
    (∀ k_deg : Nat, 1 ≤ k_deg → k_deg + 1 ≤ n →
      (∀ k : Nat, 2 ≤ k → k ≤ k_deg → t lam k = t mu k) →
      t lam (k_deg + 1) ≠ t mu (k_deg + 1) → k_deg ≤ s + 1)
  bound ∧ (∀ N : Nat, rows lam ≤ N → rows mu ≤ N → bound)
```

Immediate internal dependencies: MomentSeparation, FirstDifferingChargeEqualsFirstDifferingShiftedMoment.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiBetaStrictAnti, TauCetiBetaSum, TauCetiBetaRecovery (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/KempChargeSeparationBound.json), [proof](Proofs/KempChargeSeparationBound.lean), [compilation evidence](evidence/KempChargeSeparationBound-compile.json).

## SharpChargeSeparationAtSizeSix: Sharpness for (4,1,1) and (3,3) (unnumbered example)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Sign-change and moment conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Shifted-row and class-sum conventions (§4, p. 3):
“Let $\lambda\vdash n$, pad its rows to a common length $d$, and put
$a_i=\lambda_i-i$. For $2\leq k\leq n$ let
\[
 T_k=\sum_{\substack{\sigma\in S_n\\
              \sigma\text{ has one }k\text{-cycle and }n-k\text{ fixed points}}}\sigma,
 \qquad
 t_k(\lambda)=\frac{1}{\dim S^\lambda}
                   \operatorname{Tr}_{S^\lambda}(T_k),
\]
where $S^\lambda$ is the complex Specht representation. This is the
class-sum eigenvalue, rather than the character of a single permutation.
The number of permutations in this class is $(n)_k/k$, where $(n)_k$ is
the falling factorial. Define the rational function
\[
 F_\lambda(z)=\prod_{i=1}^d\frac{z-a_i}{z+i}.
\]”

Unnumbered sharpness result (p. 4):
“For $\lambda=(4,1,1)$ and $\mu=(3,3)$, the prefix differences are
$(1,-1,0)$ and $s=1$. The degree-two shifted moments agree and the
degree-three difference is $36$. Thus $T_3$ is the first separating charge,
with eigenvalues $4$ and $-8$, and the bound $s+2=3$ is attained.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §6, first example, p. 4. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint SharpChargeSeparationAtSizeSix: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 6, first unnumbered example, printed/PDF p. 4, with section 1 moment/sign-change conventions and section 4 actual Specht class-sum conventions. Source URL: https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=4. Read the complete local six-page PDF and TeX, the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, and the independent final-English-audit, character-bridge, proof-geometry, alternant-route and bounded-testing reports in evidence/research/. The defect report identifies no statement defect in this exact result. Its correction to Kemp (5.23) concerns an older illustrative formula; it does not replace the present example or its correctly normalized eigenvalues. The final English audit and bounded-testing report independently confirm this example's stated values. No missing correction was identified. Local sources were accessible; live GitHub URLs and the external original papers were not independently retrieved in this translation pass. The article remains authoritative; no portal substitution applies. No material owner amendment or request ID applies to this endpoint. input.request requires actual class-sum eigenvalues, consistently with the article; that convention is retained without inventing an article defect.

The two local Nat.Partition 6 values are constructed from exactly the multisets {4,1,1} and {3,3}, retaining multiplicities. Nat.Partition.ofSums only removes zero parts; neither input contains zero. Eq.refl 6 supplies the definitional sum certificate and is not a new mathematical assumption. YoungDiagram.ofPartition orders the rows in decreasing order, and rowLen provides zero padding, so the common length is 3 and mu's third row is zero. Fin 3 index i represents article index i+1. The shifted rows subtract i+1 in Real, preserving negative values. P is the actual finite shifted power sum, including the degree-zero convention. D enumerates all row-prefix differences j=0,1,2,3 in order. List.tail removes just the empty prefix to express the article's displayed (1,-1,0), whereas s uses the entire list including that initial zero. List.signVariations ignores zeros and counts adjacent changes of nonzero sign, exactly as stipulated. Filtered finite prefix sums remain symbolic.

For each partition nu, S is the actual complex Specht representation TauCeti.spechtModuleℂ nu. In the asserted cycle range, Mathlib cycleType omits fixed points, so cycleType sigma={k} on Fin 6 specifies precisely one k-cycle and 6-k fixed points. The finite filter includes each such permutation once. T is its class-sum action using FDRep.ρ, and t is its complex trace divided by the complex dimension. There is no unconstrained charge parameter, assumed character-moment bridge, or replacement by a single-permutation character. The conclusion retains the prefix values, s=1, degree-two moment equality, degree-three difference 36, actual eigenvalues 4 and -8, equality for every available lower charge index 2<=k<3, inequality at index 3, and attainment s+2=3. These last lower-index equalities and the inequality express precisely that T3 is the first separating charge. No individual proof steps or additional endpoint are translated.

The exact type elaborated successfully as the proposition-valued diagnostic declaration SharpChargeSeparationAtSizeSix in /home/lazyinspirit/Projects/kemp-casimir-separation-lean/evidence/agent-work/translator-cbbfc5dd-7abf-46eb-825b-0336af6e2441/Check.lean, using the existing compiled TauCeti.RepresentationTheory.Symmetric.Specht.Complex, Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram, Mathlib.GroupTheory.Perm.Cycle.Type and Mathlib.Data.List.SignVariations modules. Check.log records SharpChargeSeparationAtSizeSix : Prop and compiler exit 0. The check used the required shared compilation-slot wrapper, with the 180-second timeout placed after slot acquisition. No upstream rebuild was performed. No compiled project prerequisite directory was available; none was needed for statement elaboration. This is an elaboration check only, not a theorem proof or an assertion that the charge bridge has been proved. No prerequisites or new proof-plan IDs were added. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem SharpChargeSeparationAtSizeSix : let lam : Nat.Partition 6 :=
  Nat.Partition.ofSums 6 ({4, 1, 1} : Multiset Nat) (Eq.refl 6)
let mu : Nat.Partition 6 :=
  Nat.Partition.ofSums 6 ({3, 3} : Multiset Nat) (Eq.refl 6)
let row : Nat.Partition 6 → Fin 3 → Real := fun nu i =>
  (YoungDiagram.rowLen (YoungDiagram.ofPartition nu) (Fin.val i) : Real)
let a : Fin 3 → Real := fun i => row lam i - ((Fin.val i + 1 : Nat) : Real)
let b : Fin 3 → Real := fun i => row mu i - ((Fin.val i + 1 : Nat) : Real)
let P : (Fin 3 → Real) → Nat → Real := fun v r =>
  Finset.sum (Finset.univ : Finset (Fin 3)) (fun i => v i ^ r)
let D : List Real := List.ofFn (fun j : Fin 4 =>
  Finset.sum
    (Finset.filter (fun i : Fin 3 => Fin.val i < Fin.val j)
      (Finset.univ : Finset (Fin 3)))
    (fun i => row lam i - row mu i))
let s : Nat := List.signVariations D
let t : Nat.Partition 6 → Nat → Complex := fun nu k =>
  let S := TauCeti.spechtModuleℂ nu
  let cycleClass : Finset (Equiv.Perm (Fin 6)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin 6) =>
        Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin 6)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
List.tail D = ([1, -1, 0] : List Real) ∧
s = 1 ∧
P a 2 = P b 2 ∧
P a 3 - P b 3 = (36 : Real) ∧
(∀ k : Nat, 2 ≤ k → k < 3 → t lam k = t mu k) ∧
t lam 3 = (4 : Complex) ∧
t mu 3 = (-8 : Complex) ∧
t lam 3 ≠ t mu 3 ∧
s + 2 = 3
```

Immediate internal dependencies: FrobeniusSingleCycleFormula, FirstDifferingChargeEqualsFirstDifferingShiftedMoment.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiPartitionRowLengthsAndCount (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SharpChargeSeparationAtSizeSix.json), [proof](Proofs/SharpChargeSeparationAtSizeSix.lean), [compilation evidence](evidence/SharpChargeSeparationAtSizeSix-compile.json).

## SharpChargeSeparationAtSizeEighty: Sharpness for the size-80 source pair (unnumbered example)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Sign-change and moment conventions (§1, p. 1):
“For a finite real list $v$, let $\Sc(v)$ be the number of adjacent sign
changes after all zero entries are removed; the empty list has value zero.
Equivalently, $\Sc(v)$ is the maximum length minus one of an alternating
nonzero-sign subsequence, with value zero when no such nonempty subsequence
exists. For a real function $h$, its number of sign changes is defined by
the same alternating-sample criterion, with the sample points ordered on
the real line. Reversing an ordered list does not change this count.

For $a=(a_1,\ldots,a_d)$ write
\[
 A_j=\sum_{i=1}^j a_i\quad(0\leq j\leq d),\qquad
 \pwr{r}{a}=\sum_{i=1}^d a_i^r,\qquad x_+=\max(x,0).
\]
In particular $A_0=0$ and $\pwr{0}{a}=d$.”

Shifted-row and class-sum conventions (§4, p. 3):
“Let $\lambda\vdash n$, pad its rows to a common length $d$, and put
$a_i=\lambda_i-i$. For $2\leq k\leq n$ let
\[
 T_k=\sum_{\substack{\sigma\in S_n\\
              \sigma\text{ has one }k\text{-cycle and }n-k\text{ fixed points}}}\sigma,
 \qquad
 t_k(\lambda)=\frac{1}{\dim S^\lambda}
                   \operatorname{Tr}_{S^\lambda}(T_k),
\]
where $S^\lambda$ is the complex Specht representation. This is the
class-sum eigenvalue, rather than the character of a single permutation.
The number of permutations in this class is $(n)_k/k$, where $(n)_k$ is
the falling factorial. Define the rational function
\[
 F_\lambda(z)=\prod_{i=1}^d\frac{z-a_i}{z+i}.
\]”

Unnumbered sharpness result, including both full partitions (pp. 4–5):
“For the source's pair in (4.16)--(4.17),
\[
\begin{aligned}
 \lambda&=(16,12,12,8,4,4,4,4,3,3,3,3,1,1,1,1),\\
 \mu&=(15,15,9,7,6,6,4,3,3,2,2,2,2,2,2),
\end{aligned}
\]
both have size $80$ and $s=5$. Exact arithmetic gives agreement of shifted
moments through degree six and degree-seven difference $38\,102\,400$.
The $T_7$ eigenvalues are $872\,000$ and $-4\,571\,200$, whose difference
is $38\,102\,400/7$. The bound is again attained.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §6, second example, pp. 4–5; reference to Kemp (4.16)–(4.17) belongs to the quoted example. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint SharpChargeSeparationAtSizeEighty: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 6, second example, printed/PDF pp. 4–5, with the section 1 moment/sign-change conventions and section 4 shifted-row and actual Specht class-sum conventions. Source: https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=4. The references (4.16)–(4.17) identify the example in Kemp's older source, not equation numbers in this article. Read the complete local six-page PDF and accompanying TeX, the complete local paper/source-status-and-corrections.txt corresponding to input.defectReport, and the character-bridge, proof-geometry, alternant-route and final-English-audit research reports. The defect report identifies no statement defect in this exact example. The reported low-degree normalization error, cycle-index terminology ambiguity and slide transcription typo do not change its statement. The final English audit independently confirms this pair's displayed numerical data. The article remains authoritative; no portal substitution or missing correction is required. Local sources were accessible; live GitHub URLs and the external original Kemp/Lassalle sources were not independently retrieved in this translation pass.

Both complete row lists occur literally. Nat.Partition.ofSums constructs partitions of exactly 80 with those multisets of positive parts; since the displayed lists are weakly decreasing, they specify precisely the article partitions. The embedded decide proofs certify only the two finite sums needed to construct these data. Both sizes are also retained as explicit conclusions. YoungDiagram.rowLen supplies zero padding, so Fin 16 is the common padded length (the second partition has 15 nonzero rows). Fin.val i represents source row index i+1, and subtraction is in Real, retaining negative shifted rows. P is the finite shifted power sum, including degree zero. The s definition enumerates all unshifted row-prefix differences j=0,...,16 in order, including both zero endpoints. List.signVariations omits zeros and counts adjacent changes of nonzero sign, exactly the article convention. Agreement through degree six includes every natural degree 0 through 6; the degree-seven difference uses lambda minus mu with the displayed positive sign.

For every partition nu, t uses TauCeti.spechtModuleℂ nu and the action of the actual finite class sum: Mathlib cycleType omits fixed points, so cycleType sigma={k}, for 2<=k<=80, specifies exactly one k-cycle and 80-k fixed points. Each such permutation occurs once. LinearMap.trace divided by Module.finrank is the article class-sum eigenvalue over Complex. The absolute T_7 values, their quotient difference, equality of all charges of indices 2 through 6, non-equality at 7, and 7=s+2 retain the full sharpness claim. No unconstrained charge parameter or character-moment bridge hypothesis is introduced. The owner's explicit convention in input.request requires these actual class-sum charges; it agrees with the article and is not a material owner amendment to this endpoint. No amendment request ID was supplied or needed.

The exact type elaborated successfully under the internal ID SharpChargeSeparationAtSizeEighty in Check.lean using the already compiled TauCeti.RepresentationTheory.Symmetric.Specht.Complex, TauCeti.Combinatorics.Young.BetaNumbers, Mathlib.GroupTheory.Perm.Cycle.Type and Mathlib.Data.List.SignVariations modules. The required shared compilation-slot command returned exit 0, with a 180-second compiler timeout placed after slot acquisition. No upstream build or new prerequisite was introduced. This checks only the proposition's elaboration and the finite partition constructors, not a proof of its moment, sign-change or actual-character conclusions. Only the selected endpoint and its defining conventions are translated; individual proof steps are omitted. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem SharpChargeSeparationAtSizeEighty : let rowsLam : List Nat :=
  [16, 12, 12, 8, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]
let rowsMu : List Nat :=
  [15, 15, 9, 7, 6, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]
let lam : Nat.Partition 80 :=
  Nat.Partition.ofSums 80 (rowsLam : Multiset Nat) (by decide)
let mu : Nat.Partition 80 :=
  Nat.Partition.ofSums 80 (rowsMu : Multiset Nat) (by decide)
let a : Fin 16 → Real := fun i =>
  (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
    ((Fin.val i + 1 : Nat) : Real)
let b : Fin 16 → Real := fun i =>
  (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real) -
    ((Fin.val i + 1 : Nat) : Real)
let P : (Fin 16 → Real) → Nat → Real := fun v r =>
  Finset.sum (Finset.univ : Finset (Fin 16)) (fun i => v i ^ r)
let s : Nat := List.signVariations
  (List.ofFn (fun j : Fin 17 =>
    Finset.sum
      (Finset.filter (fun i : Fin 16 => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin 16)))
      (fun i =>
        (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
        (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real))))
let t : Nat.Partition 80 → Nat → Complex := fun nu k =>
  let S := TauCeti.spechtModuleℂ nu
  let cycleClass : Finset (Equiv.Perm (Fin 80)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin 80) =>
        Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin 80)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
List.sum rowsLam = 80 ∧
List.sum rowsMu = 80 ∧
s = 5 ∧
(∀ r : Nat, r ≤ 6 → P a r = P b r) ∧
P a 7 - P b 7 = (38102400 : Real) ∧
(∀ k : Nat, 2 ≤ k → k < 7 → t lam k = t mu k) ∧
t lam 7 = (872000 : Complex) ∧
t mu 7 = (-4571200 : Complex) ∧
t lam 7 - t mu 7 = (38102400 : Complex) / (7 : Complex) ∧
t lam 7 ≠ t mu 7 ∧
(7 : Nat) = s + 2
```

Immediate internal dependencies: FrobeniusSingleCycleFormula, FirstDifferingChargeEqualsFirstDifferingShiftedMoment.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiPartitionRowLengths, TauCetiPartitionRowCount, MathlibSignVariationsCast (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SharpChargeSeparationAtSizeEighty.json), [proof](Proofs/SharpChargeSeparationAtSizeEighty.lean), [compilation evidence](evidence/SharpChargeSeparationAtSizeEighty-compile.json).

## ExactArithmeticChecksThroughSizeThirtyFive: Finite exact-arithmetic verification through size 35 (unnumbered reported check)

Main result; compiled and axiom-checked.

### Article

Reported computational result, with its stated limitation (p. 5):
“The reproducible testing report accounts for all $341\,967\,682$ distinct
same-size partition pairs through size $35$; pairs with different second
moments are separated immediately, and all remaining collision pairs are
checked individually. Separate exact tests cover repeated entries, negative
entries, rational entries, padding, and common translation. Small character
values were checked both by the Frobenius formula and independent rim-hook
enumeration. These finite checks are evidence, not the proof above.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §6, reproducible testing report paragraph, p. 5; explicitly finite evidence, not a general proof. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint ExactArithmeticChecksThroughSizeThirtyFive: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 6, reproducible-testing paragraph, printed/PDF p. 5; https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=5. The mathematical predicate being checked is specified in the accompanying evidence/research/counterexample-testing/REPORT.md, sections Formulation and conventions and Reproducible results, and implemented in test_conjecture.py. Read the complete local TeX and directly extracted all six local PDF pages, the complete paper/source-status-and-corrections.txt corresponding to input.defectReport, the final English audit, the testing report and its three programs, and the relevant retained JSON results. The PDF SHA256 is a202a0587c5d048dd6884b55b2e09ba23f96d7db33df6a2ee40854c3b34e362b, matching the English source freeze. The defect report identifies no statement defect in this exact finite-testing endpoint. Its low-degree character correction, cycle-index terminology clarification and slide transcription correction concern other statements. No missing correction was identified. Local sources were accessible. Live GitHub URLs and external original papers were not independently retrieved in this translation pass; no claim of live source verification is made. The article remains authoritative, with no portal substitution or owner amendment.

The type translates the numerical coverage and bounded mathematical conclusion of the reported partition check. The first conjunct counts unordered distinct pairs exactly once: a set of p partitions has Nat.choose p 2 such pairs, summed over sizes 2 through 35 inclusive. Sizes zero and one have no distinct partition pairs, so this is also all pairs through size 35. The second conjunct asserts the moment-separation predicate for every such pair, including all second-moment collisions. Universal quantification over lam and mu considers both orders, which is equivalent to checking unordered pairs because the predicate is symmetric. It adds neither a collision hypothesis nor a restriction to sampled partitions. The source report records 340799198 pairs separated in degree two and 1168484 individually checked collision pairs; these sum to the retained 341967682 total. The split and the testing algorithm are verification procedures, not additional hypotheses or translated proof steps.

Nat.Partition n supplies the two partitions of the same size. YoungDiagram.ofPartition sorts their parts into the canonical decreasing rows, and rowLen supplies zero padding. d is the maximum of their numbers of rows, given by colLen at column zero. Fin d index i represents source index i+1. Both row lengths and indices are cast to Int before subtraction, retaining negative shifted rows exactly. The filtered sums enumerate all prefix differences j=0,...,d, including the initial and final zero. The common index shifts cancel in a i-b i, so D is precisely the cumulative unshifted row difference. List.signVariations omits zeros and counts adjacent sign changes, with zero for an empty or all-zero sequence. P is the exact integer power sum, including degree zero. Since these shifted rows are integers, integer power-sum equality and inequality are equivalent to their real counterparts under the injective integer embedding; no rounding or truncated natural subtraction is used. The natural witness m with m>=2 represents exactly the nonnegative integer degrees in the reported moment bound. Both inclusive bounds 2<=m<=s+2 are retained. The finite size restriction is explicit and is not generalized away using MomentSeparation.

The paragraph also describes auxiliary testing provenance, rather than giving further universally quantified theorem statements: the accompanying report records 12312 selected padding/translation checks; 82441 equal-sum pairs of integer lists of lengths 2 through 7 with entries 0 through 6, allowing repetitions; 19993 seeded unequal integer-list pairs including negative entries; 2996 seeded unequal exact-rational list pairs; and 2375 small cycle eigenvalues for partitions of sizes 2 through 12 cross-checked using Frobenius and independent rim-hook enumeration, including two-row padding, together with 6188 first-distinguishing-index comparisons. These bounded program-execution claims are retained here as source provenance. They are not replaced by claims about all real or rational lists, all padding or translations, or unrestricted character formulas, and the Lean proposition does not certify execution of those Python programs. No auxiliary test corpus is assumed as a mathematical hypothesis. This endpoint is the finite partition moment check, not the general charge-separation theorem. In particular, consistent with input.request, it is not presented as a full formal proof of the physical conjecture; it introduces neither an unconstrained charge parameter nor an assumed character-moment bridge. No material owner clarification changes this selected endpoint, so no owner-amendment request ID applies.

The exact type elaborated successfully under its internal declaration name ExactArithmeticChecksThroughSizeThirtyFive in Check.lean, using specific existing compiled Mathlib partition/YoungDiagram, sign-variation, binomial-coefficient and natural finite-interval modules. Check.log records success. The compiler was run through the required shared compilation slot with the 180-second timeout starting after slot acquisition. No upstream rebuild was performed, no prerequisite IDs were added, and no compiled project-prerequisite module was available. The diagnostic definition checks elaboration of the proposition only: it is not a proof, a formal verification of the Python implementation, or a rerun of the 341967682-pair search. The theorem value is therefore null. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem ExactArithmeticChecksThroughSizeThirtyFive : (Finset.sum (Finset.Icc (2 : Nat) 35)
    (fun n : Nat => Nat.choose (Fintype.card (Nat.Partition n)) 2) =
  (341967682 : Nat)) ∧
∀ (n : Nat), 2 ≤ n → n ≤ 35 →
  ∀ (lam mu : Nat.Partition n), lam ≠ mu →
    let d : Nat := Nat.max
      (YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0)
      (YoungDiagram.colLen (YoungDiagram.ofPartition mu) 0)
    let a : Fin d → Int := fun i =>
      (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Int) -
        ((Fin.val i + 1 : Nat) : Int)
    let b : Fin d → Int := fun i =>
      (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Int) -
        ((Fin.val i + 1 : Nat) : Int)
    let D : Fin (d + 1) → Int := fun j =>
      Finset.sum
        (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
          (Finset.univ : Finset (Fin d)))
        (fun i => a i - b i)
    let s : Nat := List.signVariations (List.ofFn D)
    let P : (Fin d → Int) → Nat → Int := fun v r =>
      Finset.sum (Finset.univ : Finset (Fin d)) (fun i => v i ^ r)
    ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m
```

Immediate internal dependencies: MomentSeparation.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ExactArithmeticChecksThroughSizeThirtyFive.json), [proof](Proofs/ExactArithmeticChecksThroughSizeThirtyFive.lean), [compilation evidence](evidence/ExactArithmeticChecksThroughSizeThirtyFive-compile.json).

## CorrectedThirdCycleClassSumNormalization: Correct third-cycle class-sum normalization (unnumbered correction)

Main result; compiled and axiom-checked.

### Article

Source notation (verbatim TeX macro definitions):
“\newcommand{\pp}[1]{\left(#1\right)_+}
\newcommand{\pwr}[2]{P_{#1}(#2)}
\newcommand{\Sc}{\operatorname{sc}}”

Partition and actual class-sum eigenvalue conventions (§4, p. 3; k=3 requires 3≤n):
“Let $\lambda\vdash n$, pad its rows to a common length $d$, and put
$a_i=\lambda_i-i$. For $2\leq k\leq n$ let
\[
 T_k=\sum_{\substack{\sigma\in S_n\\
              \sigma\text{ has one }k\text{-cycle and }n-k\text{ fixed points}}}\sigma,
 \qquad
 t_k(\lambda)=\frac{1}{\dim S^\lambda}
                   \operatorname{Tr}_{S^\lambda}(T_k),
\]
where $S^\lambda$ is the complex Specht representation. This is the
class-sum eigenvalue, rather than the character of a single permutation.
The number of permutations in this class is $(n)_k/k$, where $(n)_k$ is
the falling factorial. Define the rational function
\[
 F_\lambda(z)=\prod_{i=1}^d\frac{z-a_i}{z+i}.
\]”

Unnumbered corrected identity, counterexample to the faulty expansion, and fixed-size cancellation (p. 5):
“The printed second equality in Kemp's (5.23), printed p.16/PDF p.17,
drops the constant contribution from the empty partition in (5.22).
The correct class-sum normalization is
\[
 t_3(\lambda)=\sum_{(i,j)\in\lambda}(j-i)^2-\binom n2,
\]
also displayed in Lassalle~\cite[\S5, p.12]{lassalle}. For $(2,1)$ at
$n=3$, the content-square sum is $2$ and the true $T_3$ eigenvalue is $-1$;
the faulty expansion gives $2$. The missing term cancels in fixed-size
comparisons, so this error does not refute the conjecture or its moment
reduction. Our proof uses the normalized Frobenius formula directly.”

[Cumulative-row sign changes separate half-BPS charge data (3 December 2026), §7, first paragraph and displayed formula, p. 5; cites Lassalle [2, §5, p. 12] and corrects Kemp (5.23), printed p. 16/PDF p. 17. Page numbers are both printed and PDF page numbers. Quotations reproduce the accompanying original TeX; the entire six-page PDF and TeX were read.](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint CorrectedThirdCycleClassSumNormalization: Cumulative-row sign changes separate half-BPS charge data (3 December 2026), section 7, first paragraph and displayed corrected identity, printed/PDF p. 5, with the actual Specht class-sum conventions in section 4, p. 3; https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf#page=5. Read the complete local six-page PDF and TeX, the complete paper/source-status-and-corrections.txt corresponding to input.defectReport, and the relevant independent character-bridge, bounded-testing and final-English-audit reports in evidence/research/. The defect report confirms that Kemp's older (5.23), printed p. 16/PDF p. 17, omits the empty-partition constant. The selected new article already states the correction t_3 = content-square sum - binomial(n,2), also attributed there to Lassalle section 5, p. 12. No statement defect or missing correction affects this selected article identity, so the article endpoint is retained without portal substitution. The illustrative (2,1) calculation and explanation of fixed-size cancellation are contextual evidence, not additional theorem endpoints or proof steps to translate. The cycle-index terminology and slide-transcription corrections do not affect this identity. Source access used local repository copies; live GitHub URLs and the cited external papers were not independently fetched in this pass. No local selected source was inaccessible. input.request requires actual cycle-sum eigenvalues, consistently with the article; no material owner amendment applies to this endpoint. Nat.Partition n supplies every partition of n, and 3 <= n preserves the article's 2 <= k <= n convention at k=3. S is the actual complex Specht representation TauCeti.spechtModuleℂ lam. Mathlib cycleType omits fixed points, so cycleType sigma = {3} on Fin n means precisely one 3-cycle and n-3 fixed points. The finite class sum includes each such permutation once, and T is its action through FDRep.ρ. Its trace divided by the complex dimension is exactly the article's t_3, rather than the normalized character of a single permutation or an unconstrained charge parameter. YoungDiagram.ofPartition lam supplies the actual diagram cells. A cell c=(r,s) uses zero-based row r and column s, so casting both coordinates before subtraction gives s-r=(s+1)-(r+1), exactly the signed content j-i, without natural truncated subtraction. Squaring and summing over cells gives the article's content-square sum, and Nat.choose n 2 is cast to Complex before subtraction. Padding does not enter this intrinsic cell formula: additional zero rows contain no cells, so no auxiliary padding parameter or row-count restriction is needed. No finite-rank, distinctness, moment-agreement or assumed-bridge hypothesis is introduced. The exact type elaborated successfully under its internal ID in /home/lazyinspirit/Projects/kemp-casimir-separation-lean/evidence/agent-work/translator-b5cd731c-5890-44af-9da0-829d2b0bd182/Check.lean, with exit 0 recorded by the compilation and /home/lazyinspirit/Projects/kemp-casimir-separation-lean/evidence/agent-work/translator-b5cd731c-5890-44af-9da0-829d2b0bd182/Check.log. The check used specific existing compiled Specht.Complex, Mathlib.GroupTheory.Perm.Cycle.Type and Mathlib.Data.Nat.Choose.Basic imports and the required shared compilation-slot command, with a 180-second compiler timeout starting after slot acquisition and no upstream rebuild. This is a proposition elaboration check only, not a proof of the theorem; value is null. No prerequisite IDs were added. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem CorrectedThirdCycleClassSumNormalization : ∀ (n : Nat) (lam : Nat.Partition n), 3 ≤ n →
  let S := TauCeti.spechtModuleℂ lam
  let cycleClass : Finset (Equiv.Perm (Fin n)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin n) =>
        Equiv.Perm.cycleType σ = ({3} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  let t : Complex :=
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  t =
    Finset.sum (YoungDiagram.cells (YoungDiagram.ofPartition lam))
      (fun c : Nat × Nat => (((Prod.snd c : Nat) : Complex) - ((Prod.fst c : Nat) : Complex)) ^ 2) -
    (Nat.choose n 2 : Complex)
```

Immediate internal dependencies: FrobeniusSingleCycleFormula.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CorrectedThirdCycleClassSumNormalization.json), [proof](Proofs/CorrectedThirdCycleClassSumNormalization.lean), [compilation evidence](evidence/CorrectedThirdCycleClassSumNormalization-compile.json).

## RealBinomialTheorem: The binomial theorem in the real numbers

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

For all $x,y\in\mathbb R$ and every $n\in\mathbb N$, $(x+y)^n=\sum_{k<n+1}\iota\binom nk\,x^k y^{n-k}$, where the powers are the integer powers, the sum is the real finite sum by recursion over $k=0,1,\ldots,n$, and $\iota$ is the canonical natural of the field. The convention includes $a^0=1$ for every real $a$, including zero.

[Alphabeta Math, item thm-binomial-theorem, Statement and power convention in Facts & Assumptions [L2]. Exact mathematical statement; typography and linked titles normalized.](https://alphabetamath.cc/item/thm-binomial-theorem)

### Lean statement

Translation source: portal. Alphabeta Math item thm-binomial-theorem, Statement and Facts & Assumptions [L2], https://alphabetamath.cc/item/thm-binomial-theorem. The selected item's article is null, so its supplied portal statement is authoritative. Natural powers preserve a^0 = 1, including a = 0; the natural-to-real cast represents ι; the range sum covers precisely k = 0,...,n with the usual recursive finite-sum meaning. The local paper/source-status-and-corrections.txt was read in full: its charge-normalization and cycle-index corrections do not affect this endpoint. No owner amendment applies. Reading limit: the portal statement was read from context.json without independently retrieving the live page. The exact type was verified as RealBinomialTheorem using existing compiled Mathlib and the required shared compilation slot. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem RealBinomialTheorem : ∀ (x y : Real) (n : Nat), (x + y) ^ n = Finset.sum (Finset.range (n + 1)) (fun k : Nat => (Nat.choose n k : Real) * x ^ k * y ^ (n - k))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibBinomialExpansion (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RealBinomialTheorem.json), [proof](Proofs/RealBinomialTheorem.lean), [compilation evidence](evidence/RealBinomialTheorem-compile.json).

## UnitIntervalPowerIntegral: Integral of a natural power on the unit interval

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $m\in\mathbb N$ and let $p_m:[0,1]\to\mathbb R$ be $p_m(x)=x^m$. Then $p_m$ is integrable on $[0,1]$ and $\int_0^1 x^m\,dx=1/\iota(m+1)$, where $\iota(m+1)$ is the canonical natural of $m+1$ in $\mathbb R$ and is positive because $m+1\ge1$.

[Alphabeta Math, item ex-polynomial-integrals-by-the-ftc, Example, first paragraph and display. The mathematical assertion is classified as theorem in this two-kind schema.](https://alphabetamath.cc/item/ex-polynomial-integrals-by-the-ftc)

### Lean statement

Translation source: portal. Alphabeta Math, item ex-polynomial-integrals-by-the-ftc, Example, first paragraph and display: https://alphabetamath.cc/item/ex-polynomial-integrals-by-the-ftc. Since item.article is null, this translates the exact supplied item.portal statement; the assertion is a theorem despite the portal's Example label. Direct portal access returned HTTP 403, so independent page verification was unavailable. The local copy of input.defectReport, paper/source-status-and-corrections.txt, was read completely; its corrections do not affect this endpoint. No owner amendment applies. Integrability is stated on the closed unit interval, the denominator is the canonical natural cast, and its positivity is retained. Mathlib's volume interval integral agrees with the classical integral for this continuous polynomial. The complete statement was checked with a proof through the required shared compilation slot using existing compiled Mathlib outputs. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem UnitIntervalPowerIntegral : ∀ (m : Nat), MeasureTheory.IntegrableOn (fun (x : Real) => x ^ m) (Set.Icc (0 : Real) (1 : Real)) MeasureTheory.volume ∧ intervalIntegral (fun (x : Real) => x ^ m) (0 : Real) (1 : Real) MeasureTheory.volume = (1 : Real) / ((m + 1 : Nat) : Real) ∧ (0 : Real) < ((m + 1 : Nat) : Real)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPowerIntegral (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/UnitIntervalPowerIntegral.json), [proof](Proofs/UnitIntervalPowerIntegral.lean), [compilation evidence](evidence/UnitIntervalPowerIntegral-compile.json).

## ContinuousNonnegativeZeroIntegral: A continuous nonnegative function with zero integral vanishes

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $a<b$ be reals and let $f:[a,b]\to\mathbb R$ be continuous on $[a,b]$, with $f(x)\ge0$ for every $x\in[a,b]$ and $\int_a^b f=0$. Then $f(x)=0$ for every $x\in[a,b]$.

[Alphabeta Math, item thm-nonnegative-continuous-with-zero-integral-vanishes, Statement, first paragraph and displays; linked foundational titles omitted without changing hypotheses.](https://alphabetamath.cc/item/thm-nonnegative-continuous-with-zero-integral-vanishes)

### Lean statement

Translation source: portal. Alphabeta Math, item thm-nonnegative-continuous-with-zero-integral-vanishes, Statement, first paragraph and displays (https://alphabetamath.cc/item/thm-nonnegative-continuous-with-zero-integral-vanishes). Selected because item.article is null; this translates the exact supplied item.portal statement. Every hypothesis and the closed-interval conclusion, including endpoints, is retained. The interval-domain function is represented by a real function with assumptions only on Set.Icc a b; its values outside that interval are unrestricted and immaterial. intervalIntegral uses Lebesgue volume and agrees with the classical integral here by continuity on the compact interval. Checked the local copy of input.defectReport, paper/source-status-and-corrections.txt: its character-normalization, cycle-index terminology and transcription corrections do not affect this endpoint. input.request makes no material owner amendment to this analytic statement. Reading limit: portal wording is the supplied exact statement, without a fresh live-portal retrieval; related TeX section 3 and the retained English audit were consulted only as context, without a fresh full-PDF review. The exact type and a minimal proof under the internal ID ContinuousNonnegativeZeroIntegral passed the specified shared-slot compiler using existing Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic outputs; axioms were only propext, Classical.choice and Quot.sound. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
theorem ContinuousNonnegativeZeroIntegral : ∀ (a b : Real) (f : Real → Real),
      a < b →
      ContinuousOn f (Set.Icc a b) →
      (∀ x : Real, x ∈ Set.Icc a b → (0 : Real) ≤ f x) →
      intervalIntegral f a b MeasureTheory.volume = (0 : Real) →
      ∀ x : Real, x ∈ Set.Icc a b → f x = (0 : Real)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPositiveContinuousIntegral (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ContinuousNonnegativeZeroIntegral.json), [proof](Proofs/ContinuousNonnegativeZeroIntegral.lean), [compilation evidence](evidence/ContinuousNonnegativeZeroIntegral-compile.json).

## FiniteRankSchurBialternant: Finite-rank Schur polynomial from bialternants

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

For a partition $\lambda$ and an integer $N\ge\ell(\lambda)$, pad $\lambda$ with zero parts to length $N$ and set $\delta_N=(N-1,N-2,\ldots,0)$. Define the alternating polynomial $a_{\lambda+\delta_N}(x_1,\ldots,x_N):=\det(x_i^{\lambda_j+N-j})_{1\le i,j\le N}$, and define $a_{\delta_N}$ by the same formula with $\lambda=\varnothing$. The finite-rank Schur polynomial is $s_\lambda(x_1,\ldots,x_N):=a_{\lambda+\delta_N}(x_1,\ldots,x_N)/a_{\delta_N}(x_1,\ldots,x_N)$. For $0\le N<\ell(\lambda)$, define $s_\lambda(x_1,\ldots,x_N):=0$. Thus a component is specified at every rank, including rank zero; empty determinants have value $1$.

[Alphabeta Math, item def-stable-schur-function-by-bialternants, Definition, finite-rank component paragraphs preceding “Well-definedness and stability.” Only this explicitly stated finite-rank component is selected; no stable inverse-limit theorem is asserted as supplied by a finite-alphabet declaration.](https://alphabetamath.cc/item/def-stable-schur-function-by-bialternants)

### Lean statement

Translation source: portal. Alphabeta Math item def-stable-schur-function-by-bialternants, Definition, finite-rank component paragraphs preceding “Well-definedness and stability,” https://alphabetamath.cc/item/def-stable-schur-function-by-bialternants. The selected item has article: null, so the exact statement supplied in item.portal is authoritative; the related article is context only. The dependent pair exposes the actual numerator, denominator and Schur polynomial, with proved determinant formulas, nonzero denominator, exact quotient identity in the fraction field, the prescribed zero polynomial when N is smaller than the row count, and the empty-determinant convention. Integer coefficients give the canonical integral polynomial; the fraction field expresses polynomial division without specializing variables or dividing by an evaluated zero Vandermonde. YoungDiagram.ofPartition represents the partition, colLen 0 is its number of rows, and rowLen j supplies zero-padded parts. Fin N uses zero-based indices i,j for source indices i+1,j+1, so rowLen j + (N - 1 - j) is exactly the stated exponent. Nat covers every allowed nonnegative rank, including N=0; no positive-rank or nonempty-partition hypothesis is introduced. The polynomial is concretely TauCeti.diagramSchurPoly, and the existing compiled bialternant and vanishing results prove its required properties; there are no assumed realization hypotheses or deferred helper obligations. No stable inverse-limit assertion or character-moment bridge is claimed. Read the complete local TeX and extracted text of all six local PDF pages, the complete paper/source-status-and-corrections.txt corresponding to input.defectReport, and relevant retained alternant-route research evidence. The report’s charge-normalization, cycle-index terminology and slide corrections do not affect this endpoint. No endpoint-specific owner amendment applies and no defect is attributed to the original article here. Reading limit: the portal was read from the supplied context rather than independently fetching its live page; unrelated research sources were not exhaustively re-audited. Checked the exact type and value as FiniteRankSchurBialternant using the required shared compilation slot, existing compiled TauCeti and Mathlib, with no upstream rebuild. Lean succeeded; axiom dependencies are propext, Classical.choice and Quot.sound only. [Defect report](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/source-status-and-corrections.txt).

```lean
def FiniteRankSchurBialternant : ∀ (n : Nat) (lam : Nat.Partition n) (N : Nat),
      Σ numerator : MvPolynomial (Fin N) Int,
      Σ denominator : MvPolynomial (Fin N) Int,
      { s : MvPolynomial (Fin N) Int //
        numerator = Matrix.det (Matrix.of (fun i j : Fin N =>
          (MvPolynomial.X i : MvPolynomial (Fin N) Int) ^
            (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val j) +
              (N - 1 - Fin.val j)))) ∧
        denominator = Matrix.det (Matrix.of (fun i j : Fin N =>
          (MvPolynomial.X i : MvPolynomial (Fin N) Int) ^ (N - 1 - Fin.val j))) ∧
        denominator ≠ 0 ∧
        (YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ N →
          algebraMap (MvPolynomial (Fin N) Int) (FractionRing (MvPolynomial (Fin N) Int)) s =
            algebraMap (MvPolynomial (Fin N) Int) (FractionRing (MvPolynomial (Fin N) Int)) numerator /
            algebraMap (MvPolynomial (Fin N) Int) (FractionRing (MvPolynomial (Fin N) Int)) denominator) ∧
        (N < YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 → s = 0) ∧
        (N = 0 → numerator = 1 ∧ denominator = 1) } := fun n lam N => by
    let μ := YoungDiagram.ofPartition lam
    let numerator : MvPolynomial (Fin N) Int := TauCeti.alternant (Fin N) Int
      (fun j => YoungDiagram.rowLen μ (Fin.val j) + (N - 1 - Fin.val j))
    let denominator : MvPolynomial (Fin N) Int := TauCeti.alternant (Fin N) Int
      (fun j => N - 1 - Fin.val j)
    let s : MvPolynomial (Fin N) Int := TauCeti.diagramSchurPoly N Int μ
    have hden : denominator ≠ 0 :=
      TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase N)
    refine ⟨numerator, denominator, s, rfl, rfl, hden, ?_, ?_, ?_⟩
    · intro h
      have hmul : s * denominator = numerator := by
        simpa only [s, numerator, denominator, YoungDiagram.betaNumber_def] using
          (TauCeti.diagramSchurPoly_mul_alternant (R := Int) N μ h)
      apply (eq_div_iff (show algebraMap (MvPolynomial (Fin N) Int)
          (FractionRing (MvPolynomial (Fin N) Int)) denominator ≠ 0 from
            (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) Int)
              (FractionRing (MvPolynomial (Fin N) Int)))).mpr hden)).mpr
      exact (map_mul (algebraMap (MvPolynomial (Fin N) Int)
        (FractionRing (MvPolynomial (Fin N) Int))) s denominator).symm.trans
          (congrArg (algebraMap (MvPolynomial (Fin N) Int)
            (FractionRing (MvPolynomial (Fin N) Int))) hmul)
    · intro h
      exact TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (R := Int) h

    · intro h
      subst N
      simp only [numerator, denominator, TauCeti.alternant_def, Matrix.det_isEmpty, and_self]
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiSchurBialternant (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FiniteRankSchurBialternant.json), [proof](Proofs/FiniteRankSchurBialternant.lean), [compilation evidence](evidence/FiniteRankSchurBialternant-compile.json).
