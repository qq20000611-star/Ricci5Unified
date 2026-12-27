import Ricci5.KummerAreaRate
import Ricci5.KummerAreaMixedSmooth
import Ricci5.KummerPatchCalculus

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual derivative in the area parameter is spatially regular
on the open patch. Joint smoothness follows after freezing its label
in the smooth normalized family. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

variable {P : BackgroundScale} {A : SchauderPatch} {δ b : ℝ} {y : Resolved}

theorem area_rate_joint_smooth (small : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    {x : E} (hx : x ∈ ball A.center δ) (i j : I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × E => areaRate P A z.1 z.2 i j) (b,x) := by
  let q := areaLabel P A
  have hm : q ∈ areaLabels capScaleThreshold δ := areaLabel_mem small valid
  have hx' : x ∈ closedBall (areaCenter q) δ := by
    rw [show areaCenter q = A.center from areaLabel_center P A]
    exact ball_subset_closedBall hx
  have sm := relative_profile_smooth (ε:=capScaleThreshold) le ((b,q),x)
    ⟨ball_subset_closedBall hb,hm,hx'⟩ i j
  have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × E => ((z.1,q),z.2)) (b,x) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have smooth := (profile_mix_smooth sm [none]).comp (b,x) d
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × E =>
      (P.a / A.scale P)^4 * excessRate (z.1,q) z.2 i j) (b,x) :=
    contDiffAt_const.mul smooth
  apply hf.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hb),
    continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hx)] with w hw hw'
  exact congrArg (fun m : Square => m i j) (area_rate_factor small valid le hw hw')

theorem area_rate_regular (small : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    {x : E} (hx : x ∈ ball A.center δ) :
    Schauder.SecondOrder.Change.EntryDiff (areaRate P A b) x := by
  intro i j
  have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : E => (b,w)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have smooth := (area_rate_joint_smooth small valid le hb hx i j).comp x d
  exact smooth.differentiableAt (by simp)

end Ricci5.Kummer.RealGeometry

