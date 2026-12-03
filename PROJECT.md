# Project

## VariationContraction: Proposition 1 (Variation contraction)

Main result; pending.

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

Main result; pending.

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

Main result; pending.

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

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: VariationContraction, PrefixEnvelopeIdentity, SeparatingPolynomialForHingeDifference, HingeMomentIntegralIdentity, RealBinomialTheorem.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/MomentSeparation.lean), [compilation evidence](evidence/MomentSeparation-compile.json).

## SeparatingPolynomialForHingeDifference: A separating polynomial, including zero plateaus (unnumbered result)

Main result; pending.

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

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SeparatingPolynomialForHingeDifference.json), [proof](Proofs/SeparatingPolynomialForHingeDifference.lean), [compilation evidence](evidence/SeparatingPolynomialForHingeDifference-compile.json).

## HingeMomentIntegralIdentity: Moment identity (unnumbered integral result)

Main result; pending.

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

Main result; pending.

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

Immediate external dependencies: TauCetiFrobeniusExpansion, TauCetiAlternantCoefficient, TauCetiComplexSpecht, TauCetiComplexCharacter, TauCetiComplexDimension, TauCetiComplexSimple, TauCetiCharacterAtClass, TauCetiCharacterDimension, TauCetiPositiveDimension (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FrobeniusSingleCycleFormula.json), [proof](Proofs/FrobeniusSingleCycleFormula.lean), [compilation evidence](evidence/FrobeniusSingleCycleFormula-compile.json).

## FirstDifferingChargeEqualsFirstDifferingShiftedMoment: Proposition 3 (First differing charge equals first differing shifted moment)

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: FrobeniusSingleCycleFormula.

Existing repository dependencies: none.

Immediate external dependencies: MathlibBinomialExpansion (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/FirstDifferingChargeEqualsFirstDifferingShiftedMoment.lean), [compilation evidence](evidence/FirstDifferingChargeEqualsFirstDifferingShiftedMoment-compile.json).

## KempChargeSeparationBound: Theorem 4 (Kemp's charge-separation bound)

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: MomentSeparation, FirstDifferingChargeEqualsFirstDifferingShiftedMoment.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiBetaStrictAnti, TauCetiBetaSum, TauCetiBetaRecovery (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/KempChargeSeparationBound.lean), [compilation evidence](evidence/KempChargeSeparationBound-compile.json).

## SharpChargeSeparationAtSizeSix: Sharpness for (4,1,1) and (3,3) (unnumbered example)

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: FrobeniusSingleCycleFormula, FirstDifferingChargeEqualsFirstDifferingShiftedMoment.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/SharpChargeSeparationAtSizeSix.lean), [compilation evidence](evidence/SharpChargeSeparationAtSizeSix-compile.json).

## SharpChargeSeparationAtSizeEighty: Sharpness for the size-80 source pair (unnumbered example)

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: FrobeniusSingleCycleFormula, FirstDifferingChargeEqualsFirstDifferingShiftedMoment.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/SharpChargeSeparationAtSizeEighty.lean), [compilation evidence](evidence/SharpChargeSeparationAtSizeEighty-compile.json).

## ExactArithmeticChecksThroughSizeThirtyFive: Finite exact-arithmetic verification through size 35 (unnumbered reported check)

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: MomentSeparation.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/ExactArithmeticChecksThroughSizeThirtyFive.lean), [compilation evidence](evidence/ExactArithmeticChecksThroughSizeThirtyFive-compile.json).

## CorrectedThirdCycleClassSumNormalization: Correct third-cycle class-sum normalization (unnumbered correction)

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: FrobeniusSingleCycleFormula.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/CorrectedThirdCycleClassSumNormalization.lean), [compilation evidence](evidence/CorrectedThirdCycleClassSumNormalization-compile.json).

## RealBinomialTheorem: The binomial theorem in the real numbers

Prerequisite; pending.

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

Prerequisite; pending.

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

Prerequisite; pending.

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

Prerequisite; pending.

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
