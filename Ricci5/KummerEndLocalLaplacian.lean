import Ricci5.KummerEndLocalSecond

/-! # Axial plus radial decomposition of the lifted Lichnerowicz operator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.EndLocal

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude)
open Kummer.Residual
open ALE (Spin fromEuler)
open EguchiHanson EguchiHanson.AngularForms
open BoltFrame (material point)
variable [FlatShape] {v : Spin} {x y z : Space4} {a r t T S α : ℝ}

open Kummer.AxisHeat ProductAtlas Parametrix AtlasHeat
open HeatGauge (eu)
open CapRead (site record)
variable {b : Tip} {U F : Tensor} {c : Arc} {f : BaseMetric.Path}
  {s : Collar.Fits S} {u : Space Space4} {W : J → Field}

variable (h : Core S v x) (j : r ∈ c.map.target)
include h j

variable (p : CapRead.Regular T S α f U) (m : t ∈ Icc 0 T)
include p m

open Spatial (standard raw raiseRaw)
variable {I : Type} [Fintype I] (ξ : Kummer.Residual.Frame Space4 I)

theorem product_lap (k : Mark.Band v) (b : Tip) (y z : Space4) :
    lich ξ.axial (spatial (Relabel.cylinder (raw (magnitude v))) (r,x))
      (sharpBlock 1 (raiseRaw (magnitude v) x))
      (spatial (lifted ((site b false c).take U) t) (r,x)) (up y) (up z) =
      Spatial.form ((record f T S U b).second (t,r) x) y z +
      Spatial.form (CapTest.linear ξ (magnitude v) (TestZone.restrict S b U t r) x) y z := by
  have n : ContDiffAt ℝ 2 (raw (magnitude v)) x := (Spatial.smooth_raw k.pos).contDiffAt.of_le (by simp)
  have l := (Spatial.radial_model k.pos h.regular ξ 0).flat
  rw [Relabel.cylindrical _ n,lap_HH _ _ _ _ _ l,inv_one,one_mul,second h j p m,
    leaf h j p m,CapTest.actual (Q:=TestZone.restrict S b U t r) k.pos h.regular ((p.deck m b r).2 x h.regular)]

end Ricci5.EndLocal
