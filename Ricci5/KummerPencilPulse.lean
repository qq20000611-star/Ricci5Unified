import Ricci5.KummerPencilColumns

/-! # Agreement of quadratic shear and the B4 pulse without third period derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}

namespace Sheet
variable {H : Sheet X}

open Balance

theorem velocity (H : Sheet X) (u : Stroke) (x : X) :
    (H.pulse u x).motion = H.advect u x := by
  rw [H.advect_val,Pulse.motion]
  simp only [at_column]
  exact congrArg (Neg.neg : X → X) (resolve _ _)

variable [FiniteDimensional ℝ X]

theorem shear_zero (H : Sheet X) (u : Stroke) (x : X) :
    (H.pulse u x).spatial.β = (H.shear u x).β := by
  rw [H.shear_val]
  exact congrArg (Neg.neg : X → X) (resolve _ _)

variable (g : H.Regular u.value x)
include g

theorem pulse_time :
    (H.pulse u x).temporal = H.mixed u x := by
  simp only [Pulse.temporal,Pulse.total,Data.neg,Data.total,Data.scale,Pulse.axial,
    t_column g,zero_smul,add_zero]
  exact congrArg (Neg.neg : X → X) (resolve _ _)

omit [FiniteDimensional ℝ X] in
theorem velocity_d :
    (H.pulse u x).motionD = H.slope u x := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [Pulse.motionD,neg_apply,sum_apply,smul_apply,d_column g,slope_at g]
  exact congrArg (Neg.neg : X → X) (resolve _ _)

theorem shear_first :
    (H.pulse u x).spatial.d = (H.shear u x).d := by
  apply ContinuousLinearMap.ext
  intro p
  rw [Pulse.horizontal,first_at g]
  simp only [Pulse.extra,d_column g,at_column,resolve,map_smul]
  rw [show (H.pulse u x).slope = u.slope from rfl,show (H.pulse u x).bend = u.bend from rfl]
  abel

theorem shear_second :
    (H.pulse u x).spatial.dd = (H.shear u x).dd := by
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousLinearMap.ext
  intro y
  rw [Pulse.mixed,second_at g]
  simp only [Pulse.extraD,Finset.sum_add_distrib,sum_apply,smul_apply,d_column g,dd_column g,
    smul_comm ((H.pulse u x).bend _),← Finset.smul_sum,resolve,map_smul]
  rw [show (H.pulse u x).slope = u.slope from rfl,show (H.pulse u x).bend = u.bend from rfl]
  abel

theorem shear_eq : (H.pulse u x).spatial = H.shear u x :=
  Prod.ext (shear_zero H u x) (Prod.ext (shear_first g) (shear_second g))

end Sheet

end Ricci5.Pencil
