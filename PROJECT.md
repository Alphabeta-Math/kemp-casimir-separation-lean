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

```lean
-- pending
```

Immediate internal dependencies: PrefixEnvelopeIdentity, OppositeSamplesMaximizerOrdering.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/VariationContraction.lean), [compilation evidence](evidence/VariationContraction-compile.json).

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

```lean
-- pending
```

Immediate internal dependencies: PrefixEnvelopeIdentity.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/OppositeSamplesMaximizerOrdering.lean), [compilation evidence](evidence/OppositeSamplesMaximizerOrdering-compile.json).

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

```lean
-- pending
```

Immediate internal dependencies: VariationContraction, PrefixEnvelopeIdentity, ContinuousNonnegativeZeroIntegral.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/SeparatingPolynomialForHingeDifference.lean), [compilation evidence](evidence/SeparatingPolynomialForHingeDifference-compile.json).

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

```lean
-- pending
```

Immediate internal dependencies: UnitIntervalPowerIntegral.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPowerIntegral (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/HingeMomentIntegralIdentity.lean), [compilation evidence](evidence/HingeMomentIntegralIdentity-compile.json).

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

```lean
-- pending
```

Immediate internal dependencies: FiniteRankSchurBialternant.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiFrobeniusExpansion, TauCetiAlternantCoefficient, TauCetiComplexSpecht, TauCetiComplexCharacter, TauCetiComplexDimension, TauCetiComplexSimple, TauCetiCharacterAtClass, TauCetiCharacterDimension, TauCetiPositiveDimension (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/FrobeniusSingleCycleFormula.lean), [compilation evidence](evidence/FrobeniusSingleCycleFormula-compile.json).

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

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPowerIntegral (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/UnitIntervalPowerIntegral.lean), [compilation evidence](evidence/UnitIntervalPowerIntegral-compile.json).

## ContinuousNonnegativeZeroIntegral: A continuous nonnegative function with zero integral vanishes

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Let $a<b$ be reals and let $f:[a,b]\to\mathbb R$ be continuous on $[a,b]$, with $f(x)\ge0$ for every $x\in[a,b]$ and $\int_a^b f=0$. Then $f(x)=0$ for every $x\in[a,b]$.

[Alphabeta Math, item thm-nonnegative-continuous-with-zero-integral-vanishes, Statement, first paragraph and displays; linked foundational titles omitted without changing hypotheses.](https://alphabetamath.cc/item/thm-nonnegative-continuous-with-zero-integral-vanishes)

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPositiveContinuousIntegral (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/ContinuousNonnegativeZeroIntegral.lean), [compilation evidence](evidence/ContinuousNonnegativeZeroIntegral-compile.json).

## FiniteRankSchurBialternant: Finite-rank Schur polynomial from bialternants

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

For a partition $\lambda$ and an integer $N\ge\ell(\lambda)$, pad $\lambda$ with zero parts to length $N$ and set $\delta_N=(N-1,N-2,\ldots,0)$. Define the alternating polynomial $a_{\lambda+\delta_N}(x_1,\ldots,x_N):=\det(x_i^{\lambda_j+N-j})_{1\le i,j\le N}$, and define $a_{\delta_N}$ by the same formula with $\lambda=\varnothing$. The finite-rank Schur polynomial is $s_\lambda(x_1,\ldots,x_N):=a_{\lambda+\delta_N}(x_1,\ldots,x_N)/a_{\delta_N}(x_1,\ldots,x_N)$. For $0\le N<\ell(\lambda)$, define $s_\lambda(x_1,\ldots,x_N):=0$. Thus a component is specified at every rank, including rank zero; empty determinants have value $1$.

[Alphabeta Math, item def-stable-schur-function-by-bialternants, Definition, finite-rank component paragraphs preceding “Well-definedness and stability.” Only this explicitly stated finite-rank component is selected; no stable inverse-limit theorem is asserted as supplied by a finite-alphabet declaration.](https://alphabetamath.cc/item/def-stable-schur-function-by-bialternants)

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiSchurBialternant (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](Proofs/FiniteRankSchurBialternant.lean), [compilation evidence](evidence/FiniteRankSchurBialternant-compile.json).
