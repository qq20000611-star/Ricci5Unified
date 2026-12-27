import Ricci5.KummerB4Quadratic
import Ricci5.KummerB4Reframe

/-! # Spatial dilation of components and coordinate derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

def Jet.dilate (h : Jet V) (s : ℝ) : Jet V :=
  (h.val,s • h.d,s^2 • h.dd)

variable (s : ℝ) (g h : Jet V) (b : Sharp V)

omit [FiniteDimensional ℝ V] in
theorem Jet.dilate_val : (g.dilate s).val = g.val := rfl
omit [FiniteDimensional ℝ V] in
theorem Jet.dilate_d : (g.dilate s).d = s • g.d := rfl
omit [FiniteDimensional ℝ V] in
theorem Jet.dilate_dd : (g.dilate s).dd = s^2 • g.dd := rfl
omit [FiniteDimensional ℝ V] in
theorem Jet.dilate_add : (g+h).dilate s = g.dilate s + h.dilate s := by
  simp [dilate,add_val,add_d,add_dd,smul_add,Prod.mk_add_mk]

omit [FiniteDimensional ℝ V] in
theorem Jet.Sym.dilate {g : Jet V} (m : g.Sym) : (g.dilate s).Sym := by
  constructor
  · exact m.base
  · intro x y z; rw [dilate_d,smul_apply,smul_apply,smul_apply,m.first]; rfl
  · intro t x y z; simp only [dilate_dd,smul_apply,m.second t x y z]
  · intro t x; simp only [dilate_dd,smul_apply,m.commute t x]
omit [FiniteDimensional ℝ V] in
theorem Jet.Metric.dilate {g : Jet V} {b : Sharp V} (m : g.Metric b) :
    (g.dilate s).Metric b := ⟨m.toSym.dilate s,m.positive,m.right,m.left⟩

theorem dilate_dc (t x y : V) :
    dc b (g.dilate s) t x y = s^2 • dc b g t x y := by
  rw [dc_apply,dc_apply,Jet.dilate_dd,Jet.dilate_d,christ_scale]
  simp only [smul_apply,map_smul,smul_smul,←sq,map_sub,smul_sub]

theorem dilate_riem (x y z : V) :
    riem (g.dilate s) b x y z = s^2 • riem g b x y z := by
  simp only [riem,curve_apply,dilate_dc,Jet.dilate_d,christ_scale,map_smul]
  module

theorem dilate_ricci (a : Frame V ι) (x y : V) :
    ricci a (g.dilate s) b x y = s^2 * ricci a g b x y := by
  simp only [ricci,Frame.tr,dilate_riem,map_smul,smul_eq_mul,Finset.mul_sum]

end Ricci5.Kummer.Residual
