import Ricci5.KummerAreaFactor

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The derivative in the relative area parameter, holding the
rescaled coordinate and the atlas fixed, retains the shell factor. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

def areaRate (P : BackgroundScale) (A : SchauderPatch) (b : ℝ) (x : E) : Square :=
  fun i j => deriv (fun c => areaEntry P A i j (c,x)) b

def excessRate (v : ℝ × AreaLabel) (x : E) : Square :=
  fun i j => mixD [none] (excessEntry v.2 i j) (v.1,x)

variable {P : BackgroundScale} {A : SchauderPatch} {δ b : ℝ} {y : Resolved} {x : E}

theorem area_error_smoothAt (small : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    (hx : x ∈ ball A.center δ) (i j : I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (areaEntryError P A i j) (b,x) := by
  let q := areaLabel P A
  have hm : q ∈ areaLabels capScaleThreshold δ := areaLabel_mem small valid
  have hx' : x ∈ closedBall (areaCenter q) δ := by
    rw [show areaCenter q = A.center from areaLabel_center P A]
    exact ball_subset_closedBall hx
  have sm := relative_profile_smooth (ε:=capScaleThreshold) le ((b,q),x)
    ⟨ball_subset_closedBall hb,hm,hx'⟩ i j
  have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × E => ((z.1,q),z.2)) (b,x) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have smooth := sm.comp (b,x) d
  have hf : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => (P.a / A.scale P)^4 * excessEntry q i j z) (b,x) :=
    contDiffAt_const.mul smooth
  apply hf.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hb),
    continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hx)] with w hw hw'
  exact area_mixed_factor small valid le hw hw' i j []

theorem area_mixed_hasDerivAt (small : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    (hx : x ∈ ball A.center δ) (i j : I) :
    HasDerivAt (fun c => areaEntry P A i j (c,x))
      (mixD [none] (areaEntryError P A i j) (b,x)) b := by
  have sm := area_error_smoothAt small valid le hb hx i j
  have path : HasDerivAt (fun c => (c,x)) ((1:ℝ),(0:E)) b :=
    (hasDerivAt_id b).prodMk (hasDerivAt_const b x)
  have chain := (sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt b path
  have hd : HasDerivAt (fun c => areaEntryError P A i j (c,x))
      (mixD [none] (areaEntryError P A i j) (b,x)) b := chain
  simpa only [areaEntryError, sub_add_cancel] using hd.add_const ((1:Square) i j)

theorem area_rate_hasDerivAt (small : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    (hx : x ∈ ball A.center δ) (i j : I) :
    HasDerivAt (fun c => areaEntry P A i j (c,x)) (areaRate P A b x i j) b :=
  (area_mixed_hasDerivAt small valid le hb hx i j).differentiableAt.hasDerivAt

theorem area_rate_factor (small : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    (hx : x ∈ ball A.center δ) :
    areaRate P A b x = (P.a / A.scale P)^4 • excessRate (b,areaLabel P A) x := by
  ext i j
  exact (area_mixed_hasDerivAt small valid le hb hx i j).deriv.trans
    (area_mixed_factor small valid le hb hx i j [none])

end Ricci5.Kummer.RealGeometry

