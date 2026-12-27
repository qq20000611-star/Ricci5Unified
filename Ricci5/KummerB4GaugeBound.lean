import Ricci5.KummerB4Geometry

/-! # Matched and tapered backgrounds including gauge remainders -/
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
theorem close : Nearby d D z.actual z.regular :=
  h.scaled.compare h.ratio h.shear h.metric
    (Nearby.refl h.gauge_bound h.metric.dist.nonneg) h.inv h.invFlat
    (fun i => (h.valid i).metric.dualAt) (fun i => (h.validFlat i).metric.dualAt)

theorem tapered (a : Frame X ι) (x y : Space X) :
    H d D (z.difference a x y) :=
  Base.baseline_diff _ _ _ h.close (h.scaled.time_close h.ratio h.shear h.time)

theorem gauge_error (a : Frame X ι) (x y : Space X) :
    H d (w*D) (fun i => z.difference a x y i - z.uncut a i x y) := by
  have e := (gauge_degree x y).coefficients (h.close.fst.pair h.metric) h.gauge
  rw [pow_one] at e
  refine e.neg.congr fun i => ?_
  rw [uncut_error,sub_right_comm,sub_self,zero_sub]
  rfl

theorem exact_bound {a : Frame X ι} (t : z.family.Exact a z.l) (x y : Space X) :
    H d (z.l^2*m+e*(z.l*m)+w*D) (z.difference a x y) := by
  have p := t.uncut_bound h.scaled h.ratio h.axisSpeed h.deriv z.kt x y
  exact (p.add' (h.gauge_error a x y)).congr fun i => by unfold uncut; abel
end Geometry

end Collar

end Ricci5.Kummer.Residual
