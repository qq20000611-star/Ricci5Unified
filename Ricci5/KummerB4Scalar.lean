import Ricci5.KummerB4Quadratic
import Ricci5.KummerB4Lichnerowicz

/-! # How perturbation slots scale with their amplitude -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (s : ℝ) (h : Jet V)
omit [FiniteDimensional ℝ V] in
theorem Jet.smul_val : (s • h).val = s • h.val := rfl
omit [FiniteDimensional ℝ V] in
theorem Jet.smul_d : (s • h).d = s • h.d := rfl
omit [FiniteDimensional ℝ V] in
theorem Jet.smul_dd : (s • h).dd = s • h.dd := rfl

theorem grad_scale (C : Bi V V) :
    grad C (s • h) = s • grad C h := by
  ext
  simp only [grad_apply,Jet.smul_val,Jet.smul_d,smul_apply,smul_sub]

theorem hess_scale (C : Bi V V) (D : Tri V V) :
    hess C D (s • h) = s • hess C D h := by
  ext
  simp only [hess_apply,gradD_apply,grad_scale,Jet.smul_val,Jet.smul_d,Jet.smul_dd,
    smul_apply,smul_add,smul_sub]

variable (a : Frame V ι) (g : Jet V) (b : Sharp V)
theorem lich_scale (x y : V) :
    lich a g b (s • h) x y = s * lich a g b h x y := by
  have e (z u t : V) : riem g b z (s • u) t = s • riem g b z u t := by
    simp only [riem,curve_apply,map_smul,smul_sub,smul_add]
  simp only [lich,rough,rmAct,hess_scale,Jet.smul_val,smul_apply,ricci,Frame.tr,map_smul,e,
    smul_eq_mul,←Finset.mul_sum]
  ring

theorem principal_scale (t : ℝ) (H : Quad V ℝ) (x y : V) :
    principal a (s • H) (t • b) x y = s * t * principal a H b x y := by
  have e (x y z u : V) : linearSlot (s • H) x y z (t • u) = s * t * linearSlot H x y z u := by
    simp only [linearSlot,koszul_apply,map_smul,smul_apply,smul_eq_mul]; ring
  simp only [principal,rawLinear,smul_apply,e,←Finset.mul_sum]
  ring

end Ricci5.Kummer.Residual
