# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  VariationContraction["VariationContraction"]
  PrefixEnvelopeIdentity --> VariationContraction
  OppositeSamplesMaximizerOrdering --> VariationContraction
  PrefixEnvelopeIdentity["PrefixEnvelopeIdentity"]
  OppositeSamplesMaximizerOrdering["OppositeSamplesMaximizerOrdering"]
  PrefixEnvelopeIdentity --> OppositeSamplesMaximizerOrdering
  MomentSeparation["MomentSeparation"]
  VariationContraction --> MomentSeparation
  PrefixEnvelopeIdentity --> MomentSeparation
  SeparatingPolynomialForHingeDifference --> MomentSeparation
  HingeMomentIntegralIdentity --> MomentSeparation
  RealBinomialTheorem --> MomentSeparation
  SeparatingPolynomialForHingeDifference["SeparatingPolynomialForHingeDifference"]
  VariationContraction --> SeparatingPolynomialForHingeDifference
  PrefixEnvelopeIdentity --> SeparatingPolynomialForHingeDifference
  ContinuousNonnegativeZeroIntegral --> SeparatingPolynomialForHingeDifference
  HingeMomentIntegralIdentity["HingeMomentIntegralIdentity"]
  UnitIntervalPowerIntegral --> HingeMomentIntegralIdentity
  FrobeniusSingleCycleFormula["FrobeniusSingleCycleFormula"]
  FiniteRankSchurBialternant --> FrobeniusSingleCycleFormula
  FirstDifferingChargeEqualsFirstDifferingShiftedMoment["FirstDifferingChargeEqualsFirstDifferingShiftedMoment"]
  FrobeniusSingleCycleFormula --> FirstDifferingChargeEqualsFirstDifferingShiftedMoment
  KempChargeSeparationBound["KempChargeSeparationBound"]
  MomentSeparation --> KempChargeSeparationBound
  FirstDifferingChargeEqualsFirstDifferingShiftedMoment --> KempChargeSeparationBound
  SharpChargeSeparationAtSizeSix["SharpChargeSeparationAtSizeSix"]
  FrobeniusSingleCycleFormula --> SharpChargeSeparationAtSizeSix
  FirstDifferingChargeEqualsFirstDifferingShiftedMoment --> SharpChargeSeparationAtSizeSix
  SharpChargeSeparationAtSizeEighty["SharpChargeSeparationAtSizeEighty"]
  FrobeniusSingleCycleFormula --> SharpChargeSeparationAtSizeEighty
  FirstDifferingChargeEqualsFirstDifferingShiftedMoment --> SharpChargeSeparationAtSizeEighty
  ExactArithmeticChecksThroughSizeThirtyFive["ExactArithmeticChecksThroughSizeThirtyFive"]
  MomentSeparation --> ExactArithmeticChecksThroughSizeThirtyFive
  CorrectedThirdCycleClassSumNormalization["CorrectedThirdCycleClassSumNormalization"]
  FrobeniusSingleCycleFormula --> CorrectedThirdCycleClassSumNormalization
  RealBinomialTheorem["RealBinomialTheorem"]
  UnitIntervalPowerIntegral["UnitIntervalPowerIntegral"]
  ContinuousNonnegativeZeroIntegral["ContinuousNonnegativeZeroIntegral"]
  FiniteRankSchurBialternant["FiniteRankSchurBialternant"]
```
