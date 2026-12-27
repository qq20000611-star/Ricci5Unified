import Ricci5.KummerB4Linear

/-! # The Ricci–DeTurck expansion with no unspecified remainder -/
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
include m s u
theorem exact_change (a : Frame V ι) (x y : V) :
    modified a g b (g+h) r x y = 2 * ricci a g b x y +
    principal a B r x y + quadratic a A (g+h).val r x y := by
  have e (i j : V) := change m s u a i j
  have e₁ := e x y
  have e₂ := e y x
  rw [terms_split _ _ _ u] at e₁
  rw [terms_split _ _ _ u,m.ricci_sym a y x, modified_sym _ u _ _ y x] at e₂
  rw [principal,quadratic]
  linear_combination (e₁+e₂)/2

end Expansion

end Ricci5.Kummer.Residual
