import Ricci5.KummerReadingInterval

/-! # Open margins for resampling a normalized cylinder -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

namespace Admits
variable (a : Admits T r t)
include a

theorem lower (h : 0 < t) : Weighted.start (early r t) < center T r t := by
  rw [center,lt_div_iff₀ (sq_pos_of_pos a.pos)]
  cases e : early r t
  · change 1/2*r^2 < _
    linarith [not_early (T:=T) e,sq_pos_of_pos a.pos]
  rw [begins e]
  change 0*r^2 < _
  linarith

theorem upper (h : t < T) : center T r t < 1 := by
  rw [center,div_lt_iff₀ (sq_pos_of_pos a.pos),start]
  have p : t-r^2 < min (T-r^2) (t-3/4*r^2) :=
    lt_min (by linarith) (by linarith [sq_pos_of_pos a.pos])
  have e : t-r^2 < max 0 (min (T-r^2) (t-3/4*r^2)) := lt_max_of_lt_right p
  linarith

theorem open_center (h : t ∈ Ioo 0 T) :
    Weighted.region (early r t) ∈ 𝓝 (center T r t,(0:E)) :=
  prod_mem_nhds (Icc_mem_nhds (a.lower h.1) (a.upper h.2)) (closedBall_mem_nhds _ one_pos)

theorem mark : (center T r t,(0:E)) ∈ Weighted.region (early r t) :=
  ⟨a.marked,mem_closedBall_self zero_le_one⟩

theorem reconstruct (x : E) :
    (Lens.zoom (start T r t) r x).act (center T r t,0) = (t,x) := by
  simp only [Lens.zoom,Lens.Map.act,Lens.Map.clock,center,Lens.dilation,smul_zero,
    add_zero,mul_div_cancel₀ _ (sq_pos_of_pos a.pos).ne',add_sub_cancel]

end Admits

theorem at_zero (r : ℝ) : early r 0 = true :=
  decide_eq_true (by positivity : 0 ≤ (3:ℝ)/4*r^2)

theorem start_cont : Continuous (fun u : ℝ × ℝ × ℝ => start u.1 u.2.1 u.2.2) := by
  unfold start; fun_prop

end Ricci5.Reading
