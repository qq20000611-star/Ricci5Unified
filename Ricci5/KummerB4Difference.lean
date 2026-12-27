import Ricci5.KummerB4ExcessD
import Ricci5.KummerB4Parallel

/-! # Exact curvature and DeTurck vector changes -/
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

theorem curvature (x y z : V) :
    riem (g+h) r y z x = riem g b y z x + curve C (changeD r A B) y z x := by
  simp only [riem,curve_apply,excessD m s u,connection m s u,map_add,m.symmetry x y]
  abel

theorem ricci_change (a : Frame V ι) (y z : V) :
    ricci a (g+h) r y z =
    ricci a g b y z + a.tr (curve C (changeD r A B) y z) := by
  simp only [ricci,Frame.tr,curvature m s u,map_add,Finset.sum_add_distrib]

theorem trace_change (a : Frame V ι) :
    vector a g b (g+h) r = a.trace r C := by
  simp only [vector,Frame.trace,sub_apply,connection m s u,add_sub_cancel_left]

theorem traceD_change (a : Frame V ι) (t : V) :
    vectorD a g b (g+h) r t + Γ t (a.trace r C) =
    a.trace r (changeD r A B t) + a.trace (derivInv r (A t)) C := by
  simp only [vectorD,Frame.trace,sub_apply,excessD m s u,connection m s u,
    inverseD m u,map_sum,map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    a.slide C r (Γ t)]
  abel

end Expansion

end Ricci5.Kummer.Residual
