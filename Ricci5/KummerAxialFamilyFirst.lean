import Ricci5.KummerAxialFamilySpatial

/-! # Computation of the lifted first-order parabolic germs -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

theorem first_of {g : Fn} (d : Cut p T)
    (a : ∀ t ∈ p.I, ∀ u, HasDerivAt (fun y => f (t,y)) (g (t,u)) u)
    (s : Local T p.α (read p T f) z) (w : Half T p.α (read p T f) z)
    (h : Local T p.α (read p T g) z) : First T p.α (read p T f) z := by
  refine ⟨Eventually.of_forall fun y => (first_der d a y).1,s,w,fun i => ?_⟩
  by_cases j : i = 0
  · exact h.congr (Eventually.of_forall fun y => by rw [(first_der d a y).2,ite_eq_left j])
  exact (Local.const 0).congr (Eventually.of_forall fun y => by
    rw [(first_der d a y).2,ite_eq_right j])

theorem regular_first (d : Cut p T) (a : Terminal.Classical p U)
    (s : GlobalU p U M) (m : 0 ≤ M) (z : Y) :
    First T p.α (read p T (U .v)) z ∧ First T p.α (read p T (U .z)) z := by
  have l := local_read (z:=z) d (GlobalU.sup s .z)
    (Full.first s zero_lt_one m (rect_strip p) a).osc
  refine ⟨first_of d a.space (local_read d (GlobalU.sup s .v)
    (Full.value s zero_lt_one m (rect_strip p) a).osc)
    (half_read d (GlobalU.sup s .v) (by linarith : M ≤ 2*M) (tick_value a s m)) l,?_⟩
  exact first_of d a.second l (half_read d (GlobalU.sup s .z) le_rfl (GlobalU.tick s))
    (local_read d (GlobalU.sup s .zz) (GlobalU.hess s))

end Ricci5.AxialFamily
