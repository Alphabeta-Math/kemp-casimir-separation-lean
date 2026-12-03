# Cumulative-row sign changes and half-BPS charge separation

## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

**✓ Lean verified**: native Steps 2–4; all 17 endpoints; Step 5 remains deferred.

AI-assisted research draft of an argument for Kemp’s Conjecture 1 on half-BPS charge separation. The English proof is in [paper/kemp-casimir-separation.pdf](paper/kemp-casimir-separation.pdf), with [editable TeX](paper/kemp-casimir-separation.tex). Independent proof, exact counterexample searches, source corrections, and Lean-supplier checks are retained in [evidence/research](evidence/research).

The public article, English PDF, TeX, and selected Lean sources and verification records are available at [getcurious.cc](https://getcurious.cc/articles/math-kemp-casimir-separation). The GitHub research repository remains private. See the [publication receipt](evidence/getcurious-publication.json) for the deployed site commit and live-file hashes. The current PDF adds the requested AI usage disclaimer and ticked Lean verification label. Original freeze and publication receipts describe their historical snapshots; the editorial revision receipt maps the new English file hashes to the unchanged mathematics and Lean sources.

The requested native Lean workflow Steps 2–4 are complete: all 17 endpoints compiled and passed the axiom audit, and the continuing coordinator verified their compiled dependency links. `deferCloseout` deliberately stops before Step 5; the full-workflow `state.complete` flag therefore remains false.

The project-local launcher uses GPT-6.1 Sol/high and at most three concurrent worker processes, as requested. mathlib, physicslib, and the owner’s string-diagram Lean proofs are authorized for reuse. The current proof’s decisive step is a real-list sign-variation lemma; no indispensable use of the diagram calculus is claimed.

**Steps 2–4 verified; Step 5 deferred.** [Main Lean theorem](Proofs/KempChargeSeparationBound.lean) · [Verification report](VERIFICATION.txt) · [Evidence hashes](verification-summary.json).

[Article](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/kemp-casimir-separation.tex)

## Dependency overview

17 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  VariationContraction["Proposition 1 (Variation<br/>contraction)"]
  PrefixEnvelopeIdentity["Prefix envelopes (unnumbered<br/>identity)"]
  OppositeSamplesMaximizerOrdering["Two opposite samples (unnumbered<br/>maximizing-index result)"]
  MomentSeparation["Theorem 2 (Moment separation)"]
  SeparatingPolynomialForHingeDifference["A separating polynomial,<br/>including zero plateaus<br/>(unnumbered result)"]
  HingeMomentIntegralIdentity["Moment identity (unnumbered<br/>integral result)"]
  FrobeniusSingleCycleFormula["Classical Frobenius single-cycle<br/>formula (1)"]
  FirstDifferingChargeEqualsFirstDifferingShiftedMoment["Proposition 3 (First differing<br/>charge equals first differing<br/>shifted moment)"]
  KempChargeSeparationBound["Theorem 4 (Kemp's<br/>charge-separation bound)"]
  SharpChargeSeparationAtSizeSix["Sharpness for (4,1,1) and (3,3)<br/>(unnumbered example)"]
  SharpChargeSeparationAtSizeEighty["Sharpness for the size-80 source<br/>pair (unnumbered example)"]
  ExactArithmeticChecksThroughSizeThirtyFive["Finite exact-arithmetic<br/>verification through size 35<br/>(unnumbered reported check)"]
  CorrectedThirdCycleClassSumNormalization["Correct third-cycle class-sum<br/>normalization (unnumbered<br/>correction)"]
  RealBinomialTheorem["The binomial theorem in the real<br/>numbers"]
  UnitIntervalPowerIntegral["Integral of a natural power on<br/>the unit interval"]
  ContinuousNonnegativeZeroIntegral["A continuous nonnegative function<br/>with zero integral vanishes"]
  FiniteRankSchurBialternant["Finite-rank Schur polynomial from<br/>bialternants"]
  OppositeSamplesMaximizerOrdering --> VariationContraction
  PrefixEnvelopeIdentity --> OppositeSamplesMaximizerOrdering
  SeparatingPolynomialForHingeDifference --> MomentSeparation
  HingeMomentIntegralIdentity --> MomentSeparation
  RealBinomialTheorem --> MomentSeparation
  VariationContraction --> SeparatingPolynomialForHingeDifference
  FrobeniusSingleCycleFormula --> FirstDifferingChargeEqualsFirstDifferingShiftedMoment
  MomentSeparation --> KempChargeSeparationBound
  FirstDifferingChargeEqualsFirstDifferingShiftedMoment --> KempChargeSeparationBound
  FirstDifferingChargeEqualsFirstDifferingShiftedMoment --> SharpChargeSeparationAtSizeSix
  FirstDifferingChargeEqualsFirstDifferingShiftedMoment --> SharpChargeSeparationAtSizeEighty
  MomentSeparation --> ExactArithmeticChecksThroughSizeThirtyFive
  FrobeniusSingleCycleFormula --> CorrectedThirdCycleClassSumNormalization
```

[Proof dependency graph](proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- Proofs/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.

## English disclosure revision

The [editorial revision receipt](publication/ai-usage-disclaimer/citation-revision.json) records the current PDF and source hashes. The mathematical body and all tracked Lean sources are unchanged. Earlier freeze and publication receipts identify their historical snapshots.
