import Ricci5.KummerA1Volterra

/-! # Restriction and rescaling of the Volterra equation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

def shorter (r t : J) : J :=
  ⟨(r:ℝ)*t,mul_nonneg r.prop.1 t.prop.1,
    (mul_le_of_le_one_right r.prop.1 t.prop.2).trans r.prop.2⟩
def shorten (r : J) (f : Track) : Track :=
  ⟨fun s => f (shorter r s),f.continuous.comp (by unfold shorter; fun_prop)⟩

@[simp] theorem shorter_last (r : J) : shorter r last = r := by
  exact Subtype.ext (mul_one (r:ℝ))

theorem shorten_eval (r t : J) (f : Track) : shorten r f t = f (shorter r t) := rfl

theorem volterra_shorten (r t : J) (f : Track) :
    volterra f (shorter r t) = (r:ℝ) * volterra (shorten r f) t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=(t:ℝ))
    (fun w => f (clip w)) (r:ℝ)
  rw [mul_zero,smul_eq_mul] at h
  rw [volterra_apply,volterra_apply]
  refine h.symm.trans (congrArg ((r:ℝ) * ·) (intervalIntegral.integral_congr ?_))
  intro s e
  rw [uIcc_of_le t.prop.1] at e
  have m : s ∈ unitSeg := ⟨e.1,e.2.trans t.prop.2⟩
  have d : (r:ℝ)*s ∈ unitSeg := (shorter r ⟨s,m⟩).prop
  simp only [clip_eq m,clip_eq d]
  rfl

theorem volterra_end (f : Track) :
    volterra f last = ∫ t in unitSeg, f (clip t) := by
  change (∫ t in (0:ℝ)..1, f (clip t)) = _
  rw [intervalIntegral.integral_of_le zero_le_one,unitSeg,integral_Icc_eq_integral_Ioc]

end Ricci5.Kummer.AxisChart
