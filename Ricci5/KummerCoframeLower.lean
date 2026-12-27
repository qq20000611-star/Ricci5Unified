import Ricci5.KummerCoframeKoszul

/-! # Regularity of the lower-index connection through cancellation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
open Pencil (Positive)
variable {V W E I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] {p x y z : V} {g h : V → Form V} {F : V → V} {R S : V → Lin V V}

namespace Adapted
variable (b : Adapted F R S g h p)
include b

theorem metric_deriv (x y z : V) :
    ContDiffAt ℝ 1 (fun t => variation F R g h t x y z) p := by
  have a := b.frame.clm_apply (contDiffAt_const (c:=x))
  have l (v : V) := b.toBasic.smooth.clm_apply (contDiffAt_const (c:=v))
  have c := b.source.fderiv_right (m:=1) (by norm_num)
  have d := (b.target.fderiv_right (m:=1) (by norm_num)).comp p
    (b.base.of_le (by norm_num))
  exact (((c.clm_apply a).clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    (((d.clm_apply (l x)).clm_apply (l y)).clm_apply (l z))

theorem twisted (x y z : V) :
    ContDiffAt ℝ 1 (fun t => twist F R g t x y z) p := by
  have a := b.base.fderiv_right (m:=1) (by norm_num)
  have d := (b.target.comp p b.base).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  exact (d.clm_apply (a.clm_apply (b.curl x y))).clm_apply
    (b.toBasic.smooth.clm_apply contDiffAt_const)

theorem lowered [FiniteDimensional ℝ V] (x y z : V) :
    ContDiffAt ℝ 1 (fun t => lower F R g t x y z) p := by
  have d := b.metric_deriv
  have r := b.twisted
  have c := (((((d x y z).add (d y x z)).sub (d z x y)).add (r x y z)).sub
    (r x z y)).sub (r y z x)
  apply (c.div_const 2).congr_of_eventuallyEq
  exact b.toBasic.near.mono fun _ k => k.koszul x y z

end Adapted

end Ricci5.Coframe
