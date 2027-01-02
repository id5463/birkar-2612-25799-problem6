import BirkarProblem6.Core.DivisorRule
import BirkarProblem6.Core.FunctorialDivisorRulePoly
import BirkarProblem6.Core.NumericalData
import BirkarProblem6.Core.WeierstrassPriceExample
import BirkarProblem6.Core.WeierstrassSectionDiscriminantRule
import BirkarProblem6.Core.DiscriminantVsJet
import BirkarProblem6.Core.AffineRuleYoneda
import BirkarProblem6.Core.AffineRuleFamily
import BirkarProblem6.Core.AffineRuleRigidity
import BirkarProblem6.Core.AffineRuleClassification
import BirkarProblem6.Core.VariableChangeAndJetSeparation
import BirkarProblem6.Core.WronskianAndPrincipalPartsSeparation
import BirkarProblem6.Rules.GmScaleAffineBridge
import BirkarProblem6.Core.AffineRuleAllWeights
import BirkarProblem6.Rules.CartierDivisorRuleInstance
import BirkarProblem6.Rules.CartierDivisorSum
import BirkarProblem6.Rules.CartierZeroDivisorSum
import BirkarProblem6.Rules.CartierZeroRule
import BirkarProblem6.Rules.CokernelAndMinors
import BirkarProblem6.Rules.FunctionFieldHeight
import BirkarProblem6.Rules.PrincipalPartsAndForms
import BirkarProblem6.Rules.RuleComparisonAndHigherDiag
import BirkarProblem6.Rules.SmithNormalForm
import BirkarProblem6.Rules.WeierstrassCommonAmbientRule
import BirkarProblem6.Rules.WeierstrassDiscriminantRuleScheme
import BirkarProblem6.Rules.WeierstrassInfinitySectionCartier
import BirkarProblem6.Rules.WeierstrassInfinitySectionChartInput
import BirkarProblem6.Rules.WeierstrassInfinitySectionDivisor
import BirkarProblem6.Rules.WeierstrassInfinitySectionPullback
import BirkarProblem6.Rules.WeierstrassInfinitySectionRankOne
import BirkarProblem6.Rules.WeierstrassInfinitySectionRule
import BirkarProblem6.Rules.WeierstrassSectionDiscriminantRuleFull
import BirkarProblem6.Rules.WeierstrassSectionDiscriminantRuleScheme
import BirkarProblem6.Rules.WeierstrassSectionRuleOfStd
import BirkarProblem6.Rules.WeierstrassUnconditional
import BirkarProblem6.StringTheory.WeierstrassDivisionPoly
import BirkarProblem6.StringTheory.WeierstrassFlex
import BirkarProblem6.StringTheory.WeierstrassFlexPointSet
import BirkarProblem6.StringTheory.WeierstrassFlexProjective
import BirkarProblem6.StringTheory.WeierstrassFlexProjectiveReduced
import BirkarProblem6.StringTheory.WeierstrassFlexReducedQuotient
import BirkarProblem6.StringTheory.WeierstrassFlexSupportPoints
import BirkarProblem6.StringTheory.WeierstrassJetCartierBridge
import BirkarProblem6.StringTheory.WeierstrassJetWronskian
import BirkarProblem6.StringTheory.WeierstrassLineContact
import BirkarProblem6.StringTheory.WeierstrassPsiSeparable
import BirkarProblem6.StringTheory.WeierstrassTangentContact

/-!
# Proposition group: A1-A3 axiom layer

Functorial divisor rule interface and numerical data calculus (`Core`), the Cartier
zero/infinity-section and section-discriminant rule instances `k sigma + p pi^* Delta` (`Rules`),
and the cubic flex / 3-division jet computations (`StringTheory` flex cluster).

Additive build root: it only re-exports `import`s, and is not itself imported by
`BirkarProblem6.lean`, so `lake build BirkarProblem6.Props.AxiomsA3` verifies exactly this
group. Cross-group imports used by members: `CY3Geometry` (`Weierstrass7Brane` and friends),
`Price` (`Rules.FunctionFieldHeight`, `Rules.RuleComparisonAndHigherDiag`), and
`External` (`Problem6Instance`).
-/
