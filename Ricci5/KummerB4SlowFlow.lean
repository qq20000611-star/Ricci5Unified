import Ricci5.KummerB4Slow
import Ricci5.KummerB4Unspliced

/-! # One and two axial derivatives in material components -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace Shift
variable (b : Shift X)
variable (g : Jet (Space X)) (k : ℝ)
theorem slow_flow (x y : X) :
    (b.slow k).flow (g.slow k) x y = k * b.flow g x y := by
  simp only [flow,Jet.slow_d,slow_n,Jet.slow_val,slow_d,stretch_up,
    map_smul,smul_apply,smul_eq_mul]
  ring

theorem slow_form :
    (b.slow k).firstForm (g.slow k) = k • b.firstForm g := by
  ext x y
  simp only [firstForm_apply,slow_flow,smul_apply,smul_eq_mul]

theorem slow_acceleration (x y : X) :
    (b.slow k).acceleration (g.slow k) x y = k^2 * b.acceleration g x y := by
  simp only [acceleration,slow_flow,flowD,Jet.slow_dd,Jet.slow_d,Jet.slow_val,slow_d,
    slow_dd,slow_n,stretch_up,map_smul,smul_apply,smul_eq_mul]
  simp only [flow,map_smul,smul_apply,smul_eq_mul]
  ring

theorem slow_time (dt : Form X) (c : X) (dc : Lin (Space X) X) (x y : X) :
    timeHH (k^2 • dt) (k^2 • c) (k^2 • dc) (g.slow k) x y =
    k^2 * timeHH dt c dc g x y := by
  simp only [timeHH,Jet.slow_val,Jet.slow_d,stretch_up,smul_apply,map_smul,smul_eq_mul]
  ring

end Shift

end Ricci5.Kummer.Residual
