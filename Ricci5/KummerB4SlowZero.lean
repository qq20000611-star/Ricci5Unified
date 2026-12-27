import Ricci5.KummerB4SlowFlow
import Ricci5.KummerB4Frozen

/-! # Frozen products and vanishing material data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

variable (g : Jet X) (k t : ℝ)
namespace Jet
theorem slow_add (f h : Jet (Space X)) : (f+h).slow t = f.slow t + h.slow t := by
  apply jet_ext <;> intros <;> simp only [slow_val,add_val,add_d,slow_d,add_dd,slow_dd,add_apply]

theorem slow_product : (g.product k).slow t = g.product k := by
  apply jet_ext
  · intro x y; rfl
  · intro x y z; simp only [slow_d,product_d,stretch_v]
  · intro x y z u; simp only [slow_dd,product_dd,stretch_v,stretch_v]

theorem slow_const (f : Form (Space X)) : (const f).slow t = const f := by
  apply jet_ext
  · intro x y; rfl
  · intro x y z; rw [slow_d]; rfl
  · intro w x y z; rw [slow_dd]; rfl
end Jet

theorem frozen_flow (x y : X) : (0 : Shift X).flow (g.product k) x y = 0 := by
  simp [Shift.flow,Shift.n,Shift.β,Shift.d,Jet.product_d]

theorem frozen_form : (0 : Shift X).firstForm (g.product k) = 0 := by
  ext x y; rw [Shift.firstForm_apply,frozen_flow]; rfl

theorem frozen_acceleration (x y : X) : (0 : Shift X).acceleration (g.product k) x y = 0 := by
  simp [Shift.acceleration,frozen_flow,Shift.flowD,Shift.n,Shift.β,Shift.d,Shift.dd,
    Jet.product_dd]

end Ricci5.Kummer.Residual
