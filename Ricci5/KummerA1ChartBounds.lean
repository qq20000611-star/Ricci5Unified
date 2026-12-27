import Ricci5.KummerA1Bounds

/-! # Assembly of all quantitative properties on a single chart domain -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


structure ChartBounds (D : Set Y) (a : ℝ) (G : MF Ix) (Z : Scalar) (A : MF N)
    (φ : Position) : Prop where
  direct : MetricBounds D a (pulled G φ)
  inverse : MetricBounds D a (mi (pulled G φ))
  christoffel : ∀ i j l, Coefficient D a 2 (fun z y => rad z * gamma (pulled G φ) i j l y)
  drift : GaugeBounds D a Z A (gauge φ)

theorem RegularChart.bounds (h : RegularChart S T R L a G Z A φ)
    (p : Fraction a) : ChartBounds (cyl S T L) a G Z A φ := by
  refine ⟨(h.direct p).bounds p h.metric.reg,
    (h.dual p).bounds p h.metric.toMetricData.inverse,fun i j l => ?_,
    h.gauge_jet p,h.reg_gauge p,h.axes.drift_reg p,h.axes.first_reg p,
    coefficient_of_norm (h.axial_gauge p).rescale,
    fun i => coefficient_of_norm (h.normal_gauge p i).rescale,fun i => ?_,h.unfrozen p⟩
  · have u := h.christoffel p i j l
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact coefficient_of_norm (u.rescale.amplitude (fun _ => u.smooth))
  exact coefficient_of_norm ((h.frozen_norm p i).rescale fun _ =>
    (h.reg_gauge p i.succ).smooth.sub (smooth_frozen _ _ _ _))

def terminal (S T R : ℝ) := Ico S T ×ˢ Metric.closedBall (0:E) R

theorem terminal_mem : z ∈ terminal S T R ↔ S ≤ z.1 ∧ z.1 < T ∧ ‖z.2‖ ≤ R := by
  simp only [terminal,Set.mem_prod,mem_Ico,Metric.mem_closedBall,dist_zero_right,and_assoc]

theorem Margin.covers (h : Margin U L S R) (v : 0 < R) (e : z ∈ terminal S T R) :
    back z ⊆ cyl U T L := by
  intro y t
  obtain ⟨d,j,r⟩ := terminal_mem.mp e
  have c := (rad_le z).trans r
  have k : (rad z / 8)^2 ≤ R^2 := by gcongr <;> linarith [rad_nn z]
  apply cyl_in
  · exact ⟨by linarith [h.1,(abs_le.mp t.1.time).1,sq_pos_of_pos v],t.2.trans_lt j⟩
  linarith [h.2,t.1.space,norm_sub_norm_le y.2 z.2]

end Ricci5.Kummer.AxisChart
