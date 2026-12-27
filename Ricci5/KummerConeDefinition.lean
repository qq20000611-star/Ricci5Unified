import Ricci5.KummerOverlapSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Core tests can now be read in both affine charts. Only a cone
patch at the actual first site calls for a local lift. -/
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine

def ConeTransitions (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν s θ H : ℝ) : Prop :=
  ∀ (b : Tip) (i : Bool) (a : C2) (h : ℝ), 0 < h → h ≤ 1 → Admissible P h (.core b i a) →
    ∀ j, ∀ x ∈ closedBall (0:E) h, ∀ z ∈ closedBall (0:E) h, x ≠ z → ‖x-z‖ < θ*h →
    ∀ f : affineDomain, CapHodgeScale.linear P.a (CenteredCap.location a x) = f.val →
    ∀ k r q, p (chartParam b i f) = .cone b k r q →
      P.a ≤ r → r < coreRadius → flatNorm q = 1 → 1/2 ≤ ‖lead k q‖ → lead i q ≠ 0 →
      CenteredCap.location a x = encodeFlat i ((r/P.a) • q) →
      ReadsPair P p ν s H (.core b i a) h j x z

end Ricci5.Kummer.RealGeometry

