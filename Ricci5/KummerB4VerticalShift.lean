import Ricci5.KummerB4FiniteRegularity
import Ricci5.KummerB4Horizontal

/-! # Mixed spatial derivatives of the actual shift along every vertical column -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


variable {Ω : Set (Chart (Space X))} {r : Chart (Space X) → Raw (Space X)}
variable {B : Chart (Space X) → Coefficient X P} {u : Chart (Space X) → Low P}
    {v : Chart (Space X) → High P} {p : Chart (Space X)}
variable [FiniteDimensional ℝ P]
namespace Strip
variable (s : Strip Ω B r) (a : Frame (Space X) ι) (k : Path P)
include s
omit [FiniteDimensional ℝ P] in
theorem column (hp : p ∈ Ω) (v : Space X) (x : X) :
    HasDerivAt (fun l => (B (step p v l)).ds (k.ordinary (step p v l)) (up x))
      (((B p).shift (k.ordinary p) 0).dd v (up x)) 0 := by
  have q₁ := lift_space (x:=p) (k.second _ _) v
  have t := ((s.smooth p hp).second v (up x)).clm_apply q₁
  simp only [step_zero,map_smul] at t
  simpa only [Coefficient.ds,bundle_apply,Coefficient.shift,Shift.dd,bundle2_apply,
    q_up,zero_smul,smul_zero,add_zero] using! t

theorem derivative_cont (k : Path P) :
    Continuous (fun x => (B x).ds (k.ordinary x)) := by
  have t : Continuous (k.ordinary (X:=X)) := by
    rw [←k.zero]
    exact k.low_cont.comp (continuous_const.prodMk continuous_id)
  have b : ContDiff ℝ 1 (fun y : Coefficient X P × Low P => y.1.ds y.2) :=
    smooth_Coefficient_ds contDiff_fst contDiff_snd
  exact b.continuous.comp (s.coefficient.prodMk t)

theorem shift_regular (a : Frame X ι) (hp : p ∈ Ω) :
    ShiftRegular (fun y => frame B k.ordinary 0 (p.1,y)) p.2 := by
  have c : Continuous (fun y : Space X => (p.1,y)) := continuous_const.prodMk continuous_id
  refine ⟨?_,fun v => ?_,(B p).shift_sym _ _ (s.smooth p hp).sym⟩
  · apply from_rays (D:=fun y => (B (p.1,y)).ds (k.ordinary (p.1,y)))
      (((s.derivative_cont k).comp c).continuousAt)
    filter_upwards [(c.tendsto p.2).eventually (s.openSet.eventually_mem (show (p.1,p.2) ∈ Ω from hp))]
      with y hy
    intro x
    simpa [step,ray,Prod.mk_add_mk] using! (s.smooth _ hy).path_deriv k x
  · apply derive a; intro x
    rcases p with ⟨t,y⟩
    simpa [step,ray,Prod.mk_add_mk] using! s.column k hp v x
end Strip
end Weak

end Ricci5.Kummer.Residual
