import Ricci5.KummerB4Difference

/-! # Exact Ricci–DeTurck change in covariant variables -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

def vectorCov (a : Frame V ι) (r : Sharp V) (T : Tri V ℝ) (H : Quad V ℝ) (x : V) :=
  a.trace r (changeD r T H x) + a.trace (derivInv r (T x)) (christ r T)

def terms (a : Frame V ι) (M : Form V) (r : Sharp V) (T : Tri V ℝ) (H : Quad V ℝ)
    (x y : V) :=
  2 * a.tr (curve (christ r T) (changeD r T H) x y) -
     (T (a.trace r (christ r T)) x y + M (vectorCov a r T H x) y + M x (vectorCov a r T H y))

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
theorem change (a : Frame V ι) (x y : V) :
    modified a g b (g+h) r x y =
    2 * ricci a g b x y + terms a (g+h).val r A B x y := by
  have e (z : V) := eq_sub_of_add_eq (traceD_change m s u a z)
  rw [modified,ricci_change m s u,lie,trace_change m s u,gradient m,e,e]
  simp only [terms,vectorCov,map_sub,sub_apply,m.symmetry (a.trace r C)]
  ring

end Expansion

end Ricci5.Kummer.Residual
