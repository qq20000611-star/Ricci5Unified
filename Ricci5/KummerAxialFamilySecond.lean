import Ricci5.KummerAxialFamilyTime
import Ricci5.KummerAxialFamilyFirst

/-! # From terminal weighted readings to the product heat regularity class -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

theorem regular (d : Cut p T) (a : Terminal.Classical p U) (s : GlobalU p U M)
    (m : 0 ≤ M) (z : Y) : Second T p.α (read p T (U .v)) z := by
  obtain ⟨h,q⟩ := regular_first d a s m z
  refine ⟨?_,h,fun i => ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y l
    exact ⟨spatial_smooth d a s m y,(time d a l).differentiableWithinAt⟩
  · by_cases j : i = 0
    · exact q.congr (Eventually.of_forall fun y => by
        rw [(first_der d a.space y).2,ite_eq_left j])
    exact (First.const 0).congr (Eventually.of_forall fun y => by
      rw [(first_der d a.space y).2,ite_eq_right j])
  apply (local_read d (GlobalU.sup s .t) (GlobalU.rate s)).congr
  filter_upwards [self_mem_nhdsWithin] with y l
  exact (time_rate d a l).symm

theorem axial (d : Cut p T) (a : Terminal.Classical p U) (z : Y) :
    ds 0 (read p T (U .v)) z = read p T (U .z) z ∧
    ds 0 (ds 0 (read p T (U .v))) z = read p T (U .zz) z := by
  have g : ds 0 (read p T (U .v)) = read p T (U .z) :=
    funext fun y => by rw [(first_der d a.space y).2,ite_eq_left rfl]
  rw [g,(first_der d a.second z).2,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

end Ricci5.AxialFamily
