import Ricci5.KummerB4Excess

/-! # The exterior covariant derivative of the connection difference -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

def changeD (r : Sharp V) (T : Tri V ℝ) (H : Quad V ℝ) : Tri V V :=
  slot3 t x y => r (koszulL (H t) x y - T t (christ r T x y))

theorem changeD_apply (r : Sharp V) (T : Tri V ℝ) (H : Quad V ℝ) (t x y : V) :
    changeD r T H t x y = r (koszul (H t) x y - T t (christ r T x y)) := rfl

variable {g h : Jet V} {b r : Sharp V}
namespace Expansion
variable (m : g.Metric b) (s : h.Sym) (u : (g+h).Metric r)
local notation "Γ" => christ b g.d
local notation "D₀" => dc b g
local notation "A" => grad (christ b g.d) h
local notation "B" => hess (christ b g.d) (dc b g) h
local notation "C" => christ r (grad (christ b g.d) h)
local notation "J" => christ r (Jet.d (g+h))
local notation "D₁" => dc r (g+h)
include m
theorem gradient (x y z : V) :
    (g+h).d x y z = A x y z + (g+h).val (Γ x y) z + (g+h).val y (Γ x z) := by
  simp only [Jet.add_val,Jet.add_d,grad_apply,add_apply]
  rw [m.compatible,m.base y]
  ring

omit m in
theorem koszul_hess (t x y z : V) :
    koszul (B t) x y z = koszul (gradD Γ D₀ h t) x y z -
      koszul A (Γ t x) y z - koszul A x (Γ t y) z - koszul A x y (Γ t z) := by
  simp only [koszul_apply,hess_apply]
  ring

include s u
theorem excessD (t x y : V) :
    D₁ t x y = D₀ t x y + changeD r A B t x y -
      Γ t (C x y) + C (Γ t x) y + C x (Γ t y) := by
  rw [← sub_add_cancel (D₁ t x y) (D₀ t x y)]
  apply u.ext
  intro z
  rw [map_add,add_apply,lower_difference m s u,gradient m,changeD_apply]
  simp only [map_add,map_sub,sub_apply,add_apply,u.right,koszul_hess,lower_excess u]
  ring

omit s in
theorem inverseD (t : V) (l : Dual V) :
    derivInv r ((g+h).d t) l =
    derivInv r (A t) l - Γ t (r l) - r (l.comp (Γ t)) := by
  apply u.ext
  intro z
  simp only [derivInv_apply,map_neg,neg_apply,map_sub,sub_apply,u.right,
    ContinuousLinearMap.comp_apply]
  rw [gradient m,u.right]
  ring

end Expansion

end Ricci5.Kummer.Residual
