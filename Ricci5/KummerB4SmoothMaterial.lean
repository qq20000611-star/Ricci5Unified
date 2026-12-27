import Ricci5.KummerB4SmoothVelocity
import Ricci5.KummerB4SlowZero

/-! # Smooth dependence of both material variations and the time term -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Shift_n {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Shift.n (b p)) := by
  unfold Shift.n; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Shift_flow {b : U → Shift X} {g : U → Jet (Space X)} {i₁ : U → X}
    {i₂ : U → X}
    (sb : ContDiff ℝ n b) (sg : ContDiff ℝ n g) (si₁ : ContDiff ℝ n i₁)
    (si₂ : ContDiff ℝ n i₂) :
    ContDiff ℝ n (fun p => Shift.flow (b p) (g p) (i₁ p) (i₂ p)) := by
  unfold Shift.flow; fun_prop

@[fun_prop] theorem smooth_Shift_firstForm {b : U → Shift X} {g : U → Jet (Space X)}
    (sb : ContDiff ℝ n b) (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => Shift.firstForm (b p) (g p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Shift.firstForm_apply]; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Shift_flowD {b : U → Shift X} {g : U → Jet (Space X)} {u : U → Space X}
    {i₁ : U → X} {i₂ : U → X}
    (sb : ContDiff ℝ n b) (sg : ContDiff ℝ n g) (su : ContDiff ℝ n u)
    (si₁ : ContDiff ℝ n i₁) (si₂ : ContDiff ℝ n i₂) :
    ContDiff ℝ n (fun p => Shift.flowD (b p) (g p) (u p) (i₁ p) (i₂ p)) := by
  unfold Shift.flowD; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Shift_acceleration {b : U → Shift X} {g : U → Jet (Space X)} {i₁ : U → X}
    {i₂ : U → X}
    (sb : ContDiff ℝ n b) (sg : ContDiff ℝ n g) (si₁ : ContDiff ℝ n i₁)
    (si₂ : ContDiff ℝ n i₂) :
    ContDiff ℝ n (fun p => Shift.acceleration (b p) (g p) (i₁ p) (i₂ p)) := by
  unfold Shift.acceleration; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Shift_timeHH {T : U → Form X} {c : U → X} {dc : U → Lin (Space X) X}
    {g : U → Jet (Space X)} {i₁ : U → X} {i₂ : U → X}
    (sT : ContDiff ℝ n T) (sc : ContDiff ℝ n c) (sdc : ContDiff ℝ n dc)
    (sg : ContDiff ℝ n g) (si₁ : ContDiff ℝ n i₁) (si₂ : ContDiff ℝ n i₂) :
    ContDiff ℝ n (fun p => Shift.timeHH (T p) (c p) (dc p) (g p) (i₁ p) (i₂ p)) := by
  unfold Shift.timeHH; fun_prop

end Ricci5.Kummer.Residual
