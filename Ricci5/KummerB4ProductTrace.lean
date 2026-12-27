import Ricci5.KummerB4Product
import Ricci5.KummerB4Lichnerowicz

/-! # Curvature and the axial second derivative on a product -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

variable (a : Frame X ι) (g : Jet X) (b : Sharp X) (k : ℝ) (h : Jet (Space X))
local notation "G" => g.product k
local notation "R" => sharpBlock k b
local notation "Γ" => christ b g.d
local notation "D₀" => dc b g
local notation "H" => hess (christ (sharpBlock k b) (Jet.d (g.product k))) (dc (sharpBlock k b) (g.product k)) h

theorem product_riem (x y z : Space X) :
    riem G R x y z = up (riem g b (v x) (v y) (v z)) := by
  simp only [riem,curve_apply,Jet.product_christ,Jet.product_dc,v_up,map_add,map_sub]

theorem product_ricci (x y : Space X) :
    ricci a.axial G R x y = ricci a g b (v x) (v y) := by
  rw [ricci,Frame.tr_axial]
  simp [product_riem,ricci,Frame.tr]

theorem product_rm (x y : Space X) :
    rmAct a.axial G R h x y = rmAct a g b h.leaf (v x) (v y) := by
  simp [rmAct,Fintype.sum_option,Frame.axial,product_riem,Jet.leaf_val]

theorem axial_hess (x y : Space X) : H axis axis x y = h.dd axis axis x y := by
  simp [hess_apply,gradD_apply,grad_apply,Jet.product_dc,Jet.product_christ]

theorem vertical_hess (t u x y : X) : H (up t) (up u) (up x) (up y) =
    hess Γ D₀ h.leaf t u x y := by
  simp only [hess_apply,gradD_apply,grad_apply,Jet.product_christ,Jet.product_dc,v_up,
    Jet.leaf_dd,Jet.leaf_d,Jet.leaf_val]

theorem product_rough (x y : Space X) :
    rough a.axial G R h x y = k⁻¹ * h.dd axis axis x y +
      ∑ i, H (up (a.e i)) (up (b (a.l i))) x y := by
  simp [rough,Fintype.sum_option,Frame.axial,axial_hess]

end Ricci5.Kummer.Residual
