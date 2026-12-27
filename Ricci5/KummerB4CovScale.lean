import Ricci5.KummerB4Dilate
import Ricci5.KummerB4Lichnerowicz

/-! # Scaling the covariant gradient, Hessian and Lichnerowicz action -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (s : ℝ) (g : Jet V) (b : Sharp V) (h : Jet V)
local notation "Γ" => christ b g.d
local notation "J" => christ b (Jet.d (g.dilate s))

theorem dilate_grad :
    grad J (h.dilate s) = s • grad Γ h := by
  ext
  simp only [grad_apply,Jet.dilate_d,Jet.dilate_val,christ_scale,smul_apply,map_smul,
    smul_sub]

theorem dilate_hess :
    hess J (dc b (g.dilate s)) (h.dilate s) =
    s^2 • hess Γ (dc b g) h := by
  ext
  simp only [hess_apply,dilate_grad,smul_apply]
  simp only [gradD_apply,Jet.dilate_dd,Jet.dilate_d,Jet.dilate_val,
    christ_scale,dilate_dc,smul_apply,map_smul,smul_eq_mul]
  ring

theorem dilate_lich (a : Frame V ι) (x y : V) :
    lich a (g.dilate s) b (h.dilate s) x y = s^2 * lich a g b h x y := by
  simp only [lich,rough,dilate_hess,Jet.dilate_val,dilate_ricci,rmAct,dilate_riem,
    map_smul,smul_apply,smul_eq_mul,←Finset.mul_sum]
  ring

end Ricci5.Kummer.Residual
