import Ricci5.KummerB4Covariant
import Ricci5.KummerB4Reframe

/-! # The exact connection difference and its differentiated Koszul formula -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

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
include m s

theorem koszul_grad (x y z : V) :
    koszul A x y z = koszul h.d x y z - h.val (Γ x y) z := by
  simp only [koszul_apply,grad_apply,m.symmetry,s.base]
  ring

theorem koszul_gradient (t x y z : V) :
    koszul (gradD Γ D₀ h t) x y z =
    koszul (h.dd t) x y z - h.val (D₀ t x y) z - h.d t (Γ x y) z := by
  simp only [koszul_apply,gradD_apply,m.symmetry,m.symmetryD,s.base,s.first]
  ring

include u

theorem connection (x y : V) : J x y = Γ x y + C x y := by
  apply u.ext
  intro z
  rw [u.lower,map_add,add_apply,christ_apply _ A,u.right,koszul_grad m s]
  simp only [Jet.add_d,Jet.add_val,add_apply,m.lower,koszul_apply]
  ring

theorem lower_difference (t x y z : V) :
    (g+h).val (D₁ t x y - D₀ t x y) z =
    koszul (gradD Γ D₀ h t) x y z - (g+h).d t (C x y) z := by
  rw [map_sub,sub_apply,u.lowerD,koszul_gradient m s,connection m s u]
  simp only [Jet.add_dd,Jet.add_val,Jet.add_d,add_apply,m.lowerD,koszul_apply,map_add]
  ring

omit m s in
theorem lower_excess (x y z : V) :
    (g+h).val (C x y) z = koszul A x y z := by rw [christ_apply,u.right]

end Expansion

end Ricci5.Kummer.Residual
