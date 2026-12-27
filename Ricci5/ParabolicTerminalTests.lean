import Ricci5.ParabolicEnergyDuality
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth terminal-zero tests, their space-time representatives and the
initial boundary term in the adjoint parabolic energy identity. -/
noncomputable section
open Set Function MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T : ℝ)

def terminalTests : Submodule ℝ (ℝ → V) where
  carrier := {v | ContDiff ℝ 1 v ∧ v T=0}
  zero_mem' := ⟨contDiff_const,rfl⟩
  add_mem' := fun {v w} hv hw => ⟨hv.1.add hw.1,by change v T+w T=0; rw [hv.2,hw.2,zero_add]⟩
  smul_mem' := fun c v hv => ⟨contDiff_const.smul hv.1,by change c • v T=0; rw [hv.2,smul_zero]⟩

variable {V T}

theorem terminal_mem (v : terminalTests V T) : MemLp v.val 2 (timeMeasure T) :=
  memLp_of_continuousOn v.property.1.continuous.continuousOn

theorem terminal_deriv_mem (v : terminalTests V T) : MemLp (deriv v.val) 2 (timeMeasure T) :=
  memLp_of_continuousOn (v.property.1.continuous_deriv_one).continuousOn

def terminalValue : terminalTests V T →ₗ[ℝ] timeL2 V T where
  toFun v := (terminal_mem v).toLp _
  map_add' := fun v w => (terminal_mem v).toLp_add (terminal_mem w)
  map_smul' := fun c v => (terminal_mem v).toLp_const_smul c

private theorem deriv_tsum_add (v w : terminalTests V T) :
    deriv (v+w).val = (deriv v.val)+(deriv w.val) := by
  funext t
  exact ((v.property.1.differentiable (by norm_num) t).hasDerivAt.add
    (w.property.1.differentiable (by norm_num) t).hasDerivAt).deriv

private theorem deriv_tsum_smul (c : ℝ) (v : terminalTests V T) :
    deriv (c • v).val = c • (deriv v.val) := by
  funext t
  exact (HasDerivAt.const_smul c (v.property.1.differentiable (by norm_num) t).hasDerivAt).deriv

def terminalDerivative : terminalTests V T →ₗ[ℝ] timeL2 V T where
  toFun v := (terminal_deriv_mem v).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(terminal_deriv_mem (v+w)).coeFn_toLp,(terminal_deriv_mem v).coeFn_toLp,
      (terminal_deriv_mem w).coeFn_toLp,Lp.coeFn_add ((terminal_deriv_mem v).toLp _) ((terminal_deriv_mem w).toLp _)]
      with t p h k total
    rw [p,total,Pi.add_apply,h,k,deriv_tsum_add]; rfl
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(terminal_deriv_mem (c • v)).coeFn_toLp,(terminal_deriv_mem v).coeFn_toLp,
      Lp.coeFn_smul c ((terminal_deriv_mem v).toLp _)] with t p h total
    simp only [RingHom.id_apply] at *
    rw [p,total,Pi.smul_apply,h,deriv_tsum_smul]; rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def terminalTrace (J : V →L[ℝ] H) : terminalTests V T →ₗ[ℝ] H where
  toFun v := J (v.val 0)
  map_add' v w := map_add J _ _
  map_smul' c v := map_smul J _ _

theorem terminal_energy_identity (hT : 0<T) (J : V →L[ℝ] H) (v : terminalTests V T) :
    2*(∫ t, ⟪J (deriv v.val t),J (v.val t)⟫_ℝ ∂timeMeasure T) = -‖J (v.val 0)‖^2 := by
  let q (t : ℝ) := ‖J (v.val t)‖^2
  let h (t : ℝ) := ⟪J (deriv v.val t), J (v.val t)⟫_ℝ
  have derivq (t : ℝ) : HasDerivAt q (2*h t) t := by
    have d := (J.hasFDerivAt.comp_hasDerivAt t (v.property.1.differentiable (by norm_num) t).hasDerivAt).norm_sq
    simpa [q,h,real_inner_comm (J (v.val t)) (J (deriv v.val t))] using d
  have ch : Continuous h := (J.continuous.comp (v.property.1.continuous_deriv (by norm_num))).inner
    (J.continuous.comp v.property.1.continuous)
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T) (f:=q)
    (fun t _ => derivq t) ((continuous_const.mul ch).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_of_le hT.le,←integral_Icc_eq_integral_Ioc,integral_const_mul] at eqn
  simpa [timeMeasure,q,h,v.property.2] using eqn

end Ricci5.Parabolic
