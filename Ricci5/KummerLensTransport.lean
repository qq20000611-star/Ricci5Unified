import Ricci5.KummerLensLink

/-! # Transport of Hölder and temporal controls and of small right hand sides -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

variable {m : I → Map} {w : Y}

namespace Link
variable (h : Link l T S m z w)
include h

theorem control (a : Controlled l S α f w) : Controlled l T α (via m f) z := by
  obtain ⟨D,d,M,p,b⟩ := a
  obtain ⟨B,k,R,q,u⟩ := h.maps d
  refine ⟨B,k,M+M*R^α,by positivity,?_⟩
  filter_upwards [b,u] with n e c
  refine ⟨fun y l => (e.1 _ (c.1 l)).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro y j x i r t v
  apply (e.2 (c.1 j) (c.1 i) (mul_pos q t) (c.2 j i t v)).trans
  rw [Real.mul_rpow q.le t.le,←mul_assoc]
  gcongr; exact le_add_of_nonneg_left p

theorem tick (a : TimeControl l S α f w) : TimeControl l T α (via m f) z := by
  obtain ⟨D,d,M,p,b⟩ := a
  obtain ⟨B,k,R,q,u⟩ := h.maps d
  refine ⟨B,k,M+M*R^(1+α),by positivity,?_⟩
  filter_upwards [b,u] with n e c
  refine ⟨fun y l => (e.1 _ (c.1 l)).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro y j x i r t v s
  apply (e.2 (c.1 j) (c.1 i) (mul_pos q t) (c.2 j i t v) (congrArg (m n).φ s)).trans
  rw [Real.mul_rpow q.le t.le,←mul_assoc]
  gcongr; exact le_add_of_nonneg_left p

theorem decay (a : Decays l S α f w) : Decays l T α (via m f) z := by
  obtain ⟨D,d,b⟩ := a.fade
  obtain ⟨B,k,R,q,u⟩ := h.maps d
  refine ⟨⟨B,k,fun ε p => ?_⟩,?_⟩
  · filter_upwards [b ε p,u] with n e c y i using e _ (c.1 i)
  intro ε p
  obtain ⟨A,g,C,r,v⟩ := h.distortion
  obtain ⟨D,d,b⟩ := a.flat (ε/C^α) (by positivity)
  obtain ⟨B,k,_,_,u⟩ := h.maps d
  refine ⟨B ∩ A,inter_mem k g,?_⟩
  filter_upwards [b,u,v] with n e c a
  intro y j x i t w d
  apply (e (c.1 j.1) (c.1 i.1) (mul_pos r w) (a j.2 i.2 w d)).trans_eq
  rw [Real.mul_rpow r.le w.le,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

end Link

end Ricci5.Lens
