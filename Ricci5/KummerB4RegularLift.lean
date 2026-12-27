import Ricci5.KummerB4Comparison

/-! # The same lifted regular tensor in the two backgrounds -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace Collar
variable {z : Collar I X}
variable {v : Points I → ChangeField X} {r t : Points I → Sharp (Space X)}
variable {D e w : I → ℝ}
namespace Geometry
variable (h : z.Geometry d m D e w)
include h
variable {v : Points I → ChangeField X} {r t : Points I → Sharp (Space X)}
variable (a : Frame X ι) (x y : Space X)
theorem cross (j : Base.Accept z.actual v r d) (k : Base.Accept z.regular v t d)
    (c : H d w v) :
    H d (w*D) (fun i =>
      Base.value a.axial x y (z.actual i) (z.rate i) (v i) (r i) -
      Base.value a.axial x y (z.regular i) (z.regularRate i) (v i) (t i) -
      z.difference a x y i) := by
  refine (Base.same_field a.axial x y h.close j k c h.small.le).congr fun i => ?_
  rw [j.formula a.axial x y,k.formula a.axial x y,difference]
  abel

theorem uncut_lift (j : Base.Accept z.actual v r d) (k : Base.Accept z.regular v t d)
    (c : H d w v) :
    H d (w*D) (fun i =>
      Base.value a.axial x y (z.actual i) (z.rate i) (v i) (r i) -
      Base.value a.axial x y (z.regular i) (z.regularRate i) (v i) (t i) -
      z.uncut a i x y) := by
  exact ((h.cross a x y j k c).add (h.gauge_error a x y)).congr fun _ => sub_add_sub_cancel _ _ _

theorem spliced_lift (j : Base.Accept z.actual v r d) (k : Base.Accept z.regular v t d)
    (c : H d w v) :
    H d D (fun i =>
      Base.value a.axial x y (z.actual i) (z.rate i) (v i) (r i) -
      Base.value a.axial x y (z.regular i) (z.regularRate i) (v i) (t i)) := by
  have s := (h.cross a x y j k c).mono (u:=D) fun i =>
    mul_le_of_le_one_left (h.metric.dist.nonneg i) (h.small.le i)
  exact (s.add (h.tapered a x y)).congr fun _ => sub_add_cancel _ _
end Geometry

end Collar

end Ricci5.Kummer.Residual
