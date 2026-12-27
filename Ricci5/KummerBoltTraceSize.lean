import Ricci5.KummerBoltTraceSquared

/-! # Pointwise estimates for the two scalar test quantities -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltTrace

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model tensor axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J Fibre live value)
open AxisHeat (E Field Y)
open BoltRate (span mass)
open CovariantScalar (lap)
variable {V : ALE.Spin} {U : Bool → J → Field} {A : J → Field}
    {p q₀ : C2} {d : Bool} {f : Quantity} {w x y : Tangent} {t u T M r : ℝ}

variable [FlatShape]

variable (k : Model V T M U)
include k

theorem small (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    CovariantScalar.Small (G V (chart u p)) (tensor (U d) t (chart u p)) (1600*M/span p) := by
  intro x y i j
  rw [length] at i j
  rw [at_chart,evaluate]
  exact (BoltRate.all k a u d p).base i j

theorem tr_bound (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    |tr V U t u d p| ≤ 8000*M/span p := by
  have b := CovariantScalar.trace_bound frame (regular k.band (chart u p)).metric
    (small k a u d p)
  rw [rank] at b
  exact b.trans_eq (by ring)

theorem sq_bound (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    sq V U t u d p ≤ (1600*M)^2/span p := by
  have b := CovariantScalar.mixed (regular k.band (chart u p)).metric (small k a u d p)
    (unit V (chart u p)).le
  apply b.trans
  rw [div_pow]
  have j := BoltRate.one p
  exact div_le_div_of_nonneg_left (sq_nonneg _) (BoltRate.pos p) (by nlinarith)

end Ricci5.BoltTrace
