import Ricci5.KummerB4ProductBlocks
import Ricci5.KummerB4Nonlinear

/-! # The blockwise physical heat operator on the tube -/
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

def interior (dt : Form (Space X)) (x y : Space X) :=
  dt x y - k * lich a.axial G R h x y

variable {k} (dt : Form (Space X)) (hk : 0 < k) (f : ∀ x y, ricci a g b x y = 0)
include hk f
theorem interior_00 :
    interior a g b k h dt axis axis = dt axis axis - h.dd axis axis axis axis - k * lap0 a g b h := by
  rw [interior,lap_00 _ _ _ _ _ f,mul_add,mul_inv_cancel_left₀ hk.ne']
  ring

theorem interior_0H (z : X) :
    interior a g b k h dt axis (up z) =
      dt axis (up z) - h.dd axis axis axis (up z) - k * lap1 a g b h z := by
  rw [interior,lap_0H _ _ _ _ _ f,mul_add,mul_inv_cancel_left₀ hk.ne']
  ring

theorem interior_HH (x y : X) :
    interior a g b k h dt (up x) (up y) =
      dt (up x) (up y) - h.dd axis axis (up x) (up y) - k * lich a g b h.leaf x y := by
  rw [interior,lap_HH _ _ _ _ _ f,mul_add,mul_inv_cancel_left₀ hk.ne']
  ring

end Ricci5.Kummer.Residual
