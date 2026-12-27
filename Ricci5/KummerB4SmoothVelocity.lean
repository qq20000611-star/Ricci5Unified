import Ricci5.KummerB4SmoothShift
import Ricci5.KummerB4Evolution

/-! # Smooth dependence of time and gauge terms in split coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_shear {c : U → X}
    (sc : ContDiff ℝ n c) :
    ContDiff ℝ n (fun p => shear (c p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [shear_apply]; fun_prop

@[fun_prop] theorem smooth_Shift_insert {b : U → Shift X} {u : U → Space X} {du : U → Lin (Space X) (Space X)}
    (sb : ContDiff ℝ n b) (su : ContDiff ℝ n u) (sdu : ContDiff ℝ n du) :
    ContDiff ℝ n (fun p => Shift.insert (b p) (u p) (du p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Shift.insert_apply,Shift.J,transport_apply]; fun_prop

@[fun_prop] theorem smooth_Shift_transportRate {F : U → X} {dc : U → Lin (Space X) X}
    (sF : ContDiff ℝ n F) (sdc : ContDiff ℝ n dc) :
    ContDiff ℝ n (fun p => Shift.transportRate (F p) (dc p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Shift.transportRate,bundle_apply]; fun_prop

@[fun_prop] theorem smooth_Shift_evolution {g : U → Jet (Space X)} {M : U → Form (Space X)} {F : U → X}
    {c : U → X} {dc : U → Lin (Space X) X} {x : U → Space X}
    {y : U → Space X}
    (sg : ContDiff ℝ n g) (sM : ContDiff ℝ n M) (sF : ContDiff ℝ n F)
    (sc : ContDiff ℝ n c) (sdc : ContDiff ℝ n dc) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => Shift.evolution (g p) (M p) (F p) (c p) (dc p) (x p) (y p)) := by
  unfold Shift.evolution; fun_prop

end Ricci5.Kummer.Residual
