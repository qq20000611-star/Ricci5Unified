import Ricci5.KummerB4Dilation
import Ricci5.KummerB4SplitLeaf

/-! # Spatial rescaling commutes with normal transport -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace Shift
variable (b : Shift X)
variable (s : ℝ)

def dilate : Shift X := (b.β,s • b.d,s^2 • b.dd)

omit [FiniteDimensional ℝ X] in
theorem dilate_β : (b.dilate s).β = b.β := rfl
omit [FiniteDimensional ℝ X] in
theorem dilate_d : (b.dilate s).d = s • b.d := rfl
omit [FiniteDimensional ℝ X] in
theorem dilate_dd : (b.dilate s).dd = s^2 • b.dd := rfl
omit [FiniteDimensional ℝ X] in
theorem dilate_J : (b.dilate s).J = b.J := rfl

theorem dilate_K (x y : Space X) : (b.dilate s).K x y = s • b.K x y := by
  simp only [K_apply,first_apply,dilate_J,dilate_d,smul_apply,map_smul]
  module

theorem dilate_B (x y : Space X) :
    (b.dilate s).normal.B x y = s • b.normal.B x y := by
  simp only [normal_B,first_apply,dilate_J,dilate_d,smul_apply,map_smul]
  module

theorem dilate_second (x y : Space X) :
    (b.dilate s).second x y = s^2 • b.second x y := by
  simp only [second_apply,dilate_J,dilate_K,dilate_dd,dilate_d,smul_apply,map_smul]
  module

theorem dilate_C (t x y : Space X) :
    (b.dilate s).normal.C t x y = s^2 • b.normal.C t x y := by
  simp only [normal_C,dilate_second,map_smul]
  module

theorem dilate_split (g : Jet (Space X)) :
    (b.dilate s).split (g.dilate s) = (b.split g).dilate s := by
  apply jet_ext
  · intro x y; rfl
  · intro x y z
    simp only [split_d,dilate_J,dilate_B,Jet.dilate_d,Jet.dilate_val,
      smul_apply,map_smul,smul_add]
  · intro t x y z
    simp only [split_dd,dilate_J,dilate_K,dilate_B,dilate_C,Jet.dilate_d,Jet.dilate_val,
      Jet.dilate_dd,smul_apply,map_smul,smul_eq_mul]
    ring

end Shift

end Ricci5.Kummer.Residual
