import Ricci5.KummerA1PathDerivative

/-! # A bounded Volterra operator on the unit interval -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

abbrev J := ↥(Icc (0:ℝ) 1)
abbrev Track := C(J,ℝ)
def last : J := ⟨1,zero_le_one,le_rfl⟩
def clip (s : ℝ) : J := projIcc 0 1 zero_le_one s

theorem clip_eq {s : ℝ} (h : s ∈ unitSeg) : clip s = ⟨s,h⟩ :=
  projIcc_of_mem _ h
theorem clip_cont : Continuous clip := continuous_projIcc (h:=zero_le_one)

def integralPath (f : Track) : Track :=
  ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), f (clip s),by
    have c := f.continuous.comp clip_cont
    exact (intervalIntegral.continuous_primitive (μ:=volume) c.intervalIntegrable 0).comp
      continuous_subtype_val⟩

theorem integralPath_bound (f : Track) : ‖integralPath f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun t => ?_)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(t:ℝ))
    (f:=fun s => f (clip s)) (fun s _ => f.norm_coe_le_norm (clip s))).trans ?_
  rw [sub_zero,abs_of_nonneg t.prop.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.prop.2

def volterra : Track →L[ℝ] Track := by
  let L : Track →ₗ[ℝ] Track := {
    toFun := integralPath
    map_add' := fun f g => ContinuousMap.ext fun _ =>
      intervalIntegral.integral_add
        ((f.continuous.comp clip_cont).intervalIntegrable _ _)
        ((g.continuous.comp clip_cont).intervalIntegrable _ _)
    map_smul' := fun r f => ContinuousMap.ext fun _ =>
      intervalIntegral.integral_smul r (fun s => f (clip s)) }
  exact L.mkContinuous 1 (fun f => by rw [one_mul]; exact integralPath_bound f)

theorem volterra_apply (f : Track) (t : J) :
    volterra f t = ∫ s in (0:ℝ)..(t:ℝ), f (clip s) := rfl

theorem volterra_le (f : Track) : ‖volterra f‖ ≤ ‖f‖ := integralPath_bound f

end Ricci5.Kummer.AxisChart
