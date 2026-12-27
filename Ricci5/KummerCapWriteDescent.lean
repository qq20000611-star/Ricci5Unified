import Ricci5.KummerCapWriteTransition

/-! # The multiplier descends and vanishes on the exterior -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open Kummer.Forms Kummer.AxisHeat
variable {U V : Tip → Spin}

open Collar (Fits)
structure Small (S : ℝ) (v : Spin) : Prop where
  toBand : Mark.Band v
  tight : 36*magnitude v ≤ S

theorem exterior_zero (s : Fits S) (h : Small S v) (U : Tip → Spin)
    (i : ChartIndex) (p : i.domain) (m : i.param p ∈ exterior S) :
    localPart v U i p = 0 := by
  cases i with
  | window => rfl
  | cap b d =>
    have k := exterior_cap_flat s.fit b d p m
    exact outside h.toBand (h.tight.trans (by linarith [s.pos])) (U b) d

theorem descent (s : Fits S) (h : Small S v) (U : Tip → Spin) (i j : ChartIndex)
    [Nonempty i.domain] [Nonempty j.domain] (p : i.domain) (q : j.domain)
    (e : i.param p = j.param q) (m : i.param p ∈ i.active S) (n : j.param q ∈ j.active S) :
    Across v U i j p q (fderiv ℂ (j.chart ∘ i.chart.symm) p.val) := by
  by_cases l : i.param p ∈ exterior S
  · intro x y
    rw [exterior_zero s h U i p l,exterior_zero s h U j q (e ▸ l)]
    rfl
  · cases i with
    | window => exact (l m).elim
    | cap b r =>
      cases j with
      | window => exact (l (e.symm ▸ n)).elim
      | cap c t => exact patch U h.toBand b c r t p q e

end Ricci5.CapWrite
