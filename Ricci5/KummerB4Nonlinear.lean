import Ricci5.KummerB4Expansion
import Ricci5.KummerB4Lichnerowicz

/-! # Principal part and explicit higher order remainder -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

theorem principal_sub (a : Frame V ι) (H : Quad V ℝ) (r b : Sharp V) (x y : V) :
    principal a H (r - b) x y = principal a H r x y - principal a H b x y := by
  have e (x y v z u : V) :
      linearSlot H x y v (z - u) = linearSlot H x y v z - linearSlot H x y v u := by
    simp only [linearSlot,koszul_apply,map_sub,sub_apply]; ring
  simp only [principal,rawLinear,sub_apply,e,Finset.sum_sub_distrib]
  ring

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
include m s u
omit [FiniteDimensional ℝ V] s in
theorem subtract_inverse : r - b = -r.comp (h.val.comp b) := by
  apply ContinuousLinearMap.ext; intro l
  have e := u.left (b l)
  rw [Jet.add_val,add_apply,m.right,map_add] at e
  rw [sub_apply,neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact by rw [←sub_eq_iff_eq_add'.mpr e.symm]; abel

theorem comparison (a : Frame V ι) (x y : V) :
    modified a g b (g+h) r x y =
    2 * ricci a g b x y - lich a g b h x y +
      (principal a B (-r.comp (h.val.comp b)) x y + quadratic a A (g+h).val r x y) := by
  rw [exact_change m s u,←subtract_inverse m u,principal_sub,principal_eq a m s]
  ring

end Expansion

end Ricci5.Kummer.Residual
