import Ricci5.KummerB4RegularLift

/-! # Cap-local cost of cutting off the regular lift -/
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
variable {D e w : I → ℝ}
namespace Geometry
variable (h : z.Geometry d m D e w)
include h
variable {v : Points I → ChangeField X} {r t : Points I → Sharp (Space X)}
variable (a : Frame X ι) (x y : Space X)
theorem flat_cost (kt : H d w z.kt) (dq : H d w z.du) :
    H d w (fun i => Base.baseline a.axial x y (z.regular i) (z.regularRate i)) := by
  have g := (gauge_degree x y).bound (h.close.right.fst.pair h.metric.right) h.gauge
  rw [pow_one] at g
  have c := (kt.sub ((h.scaled.lapse.mul_left dq).times 2)).mul_right (H.const d (q x))
  refine ((c.mul_right (H.const d (q y))).sub g).congr fun i => ?_
  rw [Collar.regular,Collar.gauge,Pi.add_apply,regularRate,SliceData.flat_change,Collar.axisGauge,SliceData.flat_eq]
  simp only [mul_assoc]; rfl

theorem cap_error (kt : H d w z.kt) (dq : H d w z.du)
    (j : Base.Accept z.actual v r d) (c : H d w v)
    {F : Points I → ℝ} (f : H d w F) :
    H d (w+w*D) (fun i =>
      Base.value a.axial x y (z.actual i) (z.rate i) (v i) (r i) - F i - z.uncut a i x y) := by
  have gi := Base.increment_bound a.axial x y j c h.small.le
  have e := ((gi.add (h.flat_cost a x y kt dq)).sub f).add' (h.gauge_error a x y)
  refine e.congr fun i => ?_
  rw [Base.value_split _ _ _ j,difference]
  abel
end Geometry

end Collar

end Ricci5.Kummer.Residual
