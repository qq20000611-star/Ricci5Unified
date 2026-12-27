import Ricci5.KummerSlopeFields

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The derivative of the operator path has the prescribed coefficient
rows throughout the closed ball, including its boundary. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

theorem SlopeBound.limit {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ s : ℝ} {A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    {d : JetRows} {t : ℝ} {q : ℝ → ℝ}
    {D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    (ha : HasDerivAt A D t) (hq : Tendsto q (𝓝[≠] t) (𝓝 0))
    (h : ∀ᶠ a in 𝓝[≠] t, SlopeBound P p ν α δ s (q a) (slope A t a) d)
    (u : WeightedC2 P p ν α δ) (y : Resolved) (x : E) (hx : x ∈ closedBall (p y).center s) :
    (p y).read P (ν+2) (TestSource.toForm (D u)) x =
      jetAction P p ν d (WeightedC2.toForm u) y x := by
  have app : Tendsto (fun a => slope A t a u) (𝓝[≠] t) (𝓝 (D u)) :=
    ((ContinuousLinearMap.apply ℝ (TestSource P ν α) u).continuous.tendsto D).comp
      (hasDerivAt_iff_tendsto_slope.mp ha)
  have read := ((TestSource.patchReadCLM P (p y) ν α x).continuous.tendsto (D u)).comp app
  have upper : Tendsto (fun a => 4 * q a * ‖u‖) (𝓝[≠] t) (𝓝 0) := by
    simpa using (hq.const_mul 4).mul_const ‖u‖
  funext j
  have err := (tendsto_pi_nhds.mp read j).sub_const
    (jetAction P p ν d (WeightedC2.toForm u) y x j)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto err.abs upper
    (h.mono fun _ b => (b u y j).sup x hx)))

end Ricci5.Kummer.RealGeometry
