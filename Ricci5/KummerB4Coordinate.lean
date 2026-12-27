import Ricci5.KummerB4Representative
import Ricci5.KummerB4Classical

/-! # Coordinate slots of both metrics, the reference drift and their combination -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


abbrev Raw (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Jet V × Sharp V × Jet V × Sharp V × Form V × ℝ × V × Lin V V

namespace Raw
variable (r : Raw V)
def back := r.1
def refInv := r.2.1
def g := r.2.2.1
def b := r.2.2.2.1
def dt := r.2.2.2.2.1
def k := r.2.2.2.2.2.1
def u := r.2.2.2.2.2.2.1
def du := r.2.2.2.2.2.2.2
variable (a : Frame V ι)
def W := r.u + r.k • vector a r.back r.refInv r.g r.b
def DW := ⇑r.du + r.k • vectorD a r.back r.refInv r.g r.b
def first : Value V := (r.g.val,r.g.d,christ r.b r.g.d,r.W a,r.k)
def rate : Rate V := ⟨r.dt,dc r.b r.g,r.DW a⟩
def expression := residual a r.k r.back r.refInv r.g r.b r.dt r.u r.du

theorem algebra (x y : V) :
    r.expression a x y = (r.first a).classical a x y (r.rate a) := by
  have h := lie_add r.g r.u (r.k • vector a r.back r.refInv r.g r.b) r.du
    (r.k • vectorD a r.back r.refInv r.g r.b) x y
  rw [lie_scale] at h
  rw [expression,residual,modified]
  change _ = r.dt x y + 2*r.k * ricci a r.g r.b x y - lie r.g (r.W a) (r.DW a) x y
  rw [W,DW,h]
  ring
end Raw
end Weak

end Ricci5.Kummer.Residual
