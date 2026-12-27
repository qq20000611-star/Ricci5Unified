import Ricci5.KummerBootstrapSpace

/-! # Time increments with a moving spatial base point -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

theorem interval_event {p : Y → Prop} (m : z ∈ slab T)
    (h : ∀ᶠ y in 𝓝[slab T] z, p y) :
    ∀ᶠ y in 𝓝[slab T] z, ∀ r ∈ uIcc z.1 y.1, p (r,y.2) := by
  obtain ⟨δ,d,l⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z d)] with y b u
  intro r c
  apply l _ (show r ∈ Icc 0 T from uIcc_subset_Icc m b c)
  rw [Metric.mem_ball,dist_comm,Prod.dist_eq,max_lt_iff] at u
  rw [dist_comm,Prod.dist_eq,max_lt_iff]
  exact ⟨(Real.dist_left_le_of_mem_uIcc c).trans_lt u.1,u.2⟩

theorem time_remainder (m : z ∈ slab T) (k : Fraction α)
    (a : Second T α F z) (p : 0 < ε) :
    ∀ᶠ y in 𝓝[slab T] z,
      ‖F y - F (z.1,y.2) - rate T F z * (y.1-z.1)‖ ≤ ε * ‖y.1-z.1‖ := by
  have q : ∀ᶠ v in 𝓝[slab T] z, Smooth T F v ∧ ‖rate T F v - rate T F z‖ ≤ ε := by
    filter_upwards [a.smooth,(a.time.cont k) (Metric.ball_mem_nhds _ p)] with v s b
    rw [mem_preimage, Metric.mem_ball,dist_eq_norm] at b
    exact ⟨s,b.le⟩
  filter_upwards [self_mem_nhdsWithin,interval_event m q] with y u v
  have b := uIcc_subset_Icc (show z.1 ∈ Icc 0 T from m) (show y.1 ∈ Icc 0 T from u)
  have l := (convex_uIcc (𝕜:=ℝ) z.1 y.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun t => F (t,y.2) - rate T F z * t)
    (f':=fun t => rate T F (t,y.2) - rate T F z)
    (fun r h => by
      have A := (v r h).1.time.hasDerivWithinAt.mono b
      simpa only [mul_one] using!
        (A.sub (((hasDerivAt_id' r).const_mul (rate T F z)).hasDerivWithinAt)))
    (fun r h => (v r h).2) left_mem_uIcc right_mem_uIcc
  rw [mul_sub,sub_sub_sub_comm]
  exact l

end Ricci5.Bootstrap
