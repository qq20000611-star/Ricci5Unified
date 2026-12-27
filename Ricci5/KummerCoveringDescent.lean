import Ricci5.KummerCoveringRadial

/-! # Agreement of the localized radius on overlapping charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open Kummer.PeriodFrame
open ALE (Spin)
open AxialFamily (patch fits)
variable {v w : Spin} {x y : C2} {r s : ℝ}

variable [FlatShape]

theorem off (v : Spin) (i : ChartIndex) (p : i.domain)
    (h : i.param p ∈ exterior patch) : localValue i (v,p.val) = 0 := by
  cases i with
  | window => rfl
  | cap b d =>
    have k := exterior_cap_flat fits.fit b d p h
    simp only [localValue,CapRead.zero fits k.le,zero_mul]

theorem same_cap (v : Spin) (b c : Tip) (d f : Bool)
    [Nonempty (ChartIndex.cap b d).domain] [Nonempty (ChartIndex.cap c f).domain]
    (p q : affineDomain) (t : chartParam b d p = chartParam c f q) :
    localValue (.cap b d) (v,p.val) = localValue (.cap c f) (v,q.val) := by
  let i := ChartIndex.cap b d
  let j := ChartIndex.cap c f
  have m : p.val ∈ i.chart.target := i.chart_target.symm ▸ p.property
  have n : i.chart.symm p.val ∈ j.chart.source := by
    rw [i.chart_symm_param p,show i.param p = j.param q from t]
    exact j.param_mem_source q
  have e := (cap_chart_formula b c d f m n).1
  have a : radiusSq p.val = radiusSq q.val := by
    rw [←(cap_radius_data b d p).2,t,e,(cap_radius_data c f q).2]
  have s : fibreSquare p.val = fibreSquare q.val := by
    change _ = Complex.normSq q.val.2 * (CapMetric.weight q.val.1)^2
    rw [← radiusSq_square,← a,radiusSq_square]
    rfl
  simp only [localValue,CapRead.keep,radial,s]

theorem same (v : Spin) (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain]
    (p : i.domain) (q : j.domain) (e : i.param p = j.param q)
    (m : i.param p ∈ i.active patch) (n : j.param q ∈ j.active patch) :
    localValue i (v,p.val) = localValue j (v,q.val) := by
  by_cases h : i.param p ∈ exterior patch
  · rw [off _ i p h,off _ j q (e ▸ h)]
  cases i with
  | window => exact (h m).elim
  | cap b d =>
    cases j with
    | window => exact (h (e.symm ▸ n)).elim
    | cap c f => exact same_cap v b c d f p q e

end Ricci5.Covering
