import Ricci5.KummerB4ShiftScale
import Ricci5.KummerB4Evolution

/-! # Parabolic scaling of both time gauges and the full combined residual -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace Shift
variable (b : Shift X)
variable (s : ℝ) (g : Jet (Space X)) (dt : Form (Space X)) (F c : X)
  (dc : Lin (Space X) X) (u : Space X) (du : Lin (Space X) (Space X))

theorem dilate_insert (x : Space X) :
    (b.dilate s).insert (s • u) (s^2 • du) x = s^2 • b.insert u du x := by
  simp only [insert_apply,dilate_d,dilate_β,dilate_J,smul_apply,map_smul]
  module

theorem dilate_rate (x : Space X) :
    transportRate (s^2 • F) (s^2 • dc) x = s^2 • transportRate F dc x := by
  simp only [transportRate,bundle_apply,smul_apply,map_smul,map_sub]
  module

theorem dilate_time (x y : Space X) :
    evolution (g.dilate s) (s^2 • dt) (s^2 • F) (s • c) (s^2 • dc) x y =
      s^2 * evolution g dt F c dc x y := by
  simp only [evolution,Jet.dilate_d,Jet.dilate_val,dilate_rate,smul_apply,map_smul,smul_eq_mul]
  ring

theorem dilate_gauge (x y : Space X) :
    lie (g.dilate s) (s • u) ((b.dilate s).insert (s • u) (s^2 • du)) x y =
    s^2 * lie g u (b.insert u du) x y := by
  simp only [lie,dilate_insert,Jet.dilate_d,Jet.dilate_val,smul_apply,map_smul,smul_eq_mul]
  ring

theorem dilate_operator {ι : Type*} [Fintype ι] (a : Frame (Space X) ι)
    (k : ℝ) (f : Jet (Space X)) (r l : Sharp (Space X)) (x y : Space X) :
    (b.dilate s).operator a k (f.dilate s) r (g.dilate s) l (s^2 • dt)
      (s^2 • F) (s • c) (s^2 • dc) (s • u) (s^2 • du) x y =
    s^2 * b.operator a k f r g l dt F c dc u du x y := by
  rw [operator,operator,dilate_time,dilate_gauge,dilate_split,dilate_split,dilate_modified]
  ring

end Shift

end Ricci5.Kummer.Residual
