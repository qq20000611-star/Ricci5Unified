import Ricci5.KummerB4Count

/-! # Removing a positive box factor from the full Hölder estimate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

theorem H.remove_scale (h : H d (u*w) (fun x => u x.1 • f x)) (e : ∀ i, 0 < u i) :
    H d w f := by
  have p := h.scale (u:=u⁻¹) (fun i => inv_nonneg.mpr (e i).le)
  have a : u⁻¹ * (u*w) = w := funext fun i => inv_mul_cancel_left₀ (e i).ne' (w i)
  rw [a] at p
  exact p.congr fun _ => inv_smul_smul₀ (e _).ne' _

theorem H.restore (h : H d w (fun x => u x.1 • f x)) (e : ∀ i, 0 < u i) :
    H d (u⁻¹*w) f :=
  (h.scale (u:=u⁻¹) fun i => inv_nonneg.mpr (e i).le).congr fun _ =>
    inv_smul_smul₀ (e _).ne' _

end Ricci5.Kummer.Residual
