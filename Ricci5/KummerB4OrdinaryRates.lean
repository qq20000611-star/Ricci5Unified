import Ricci5.KummerB4Strip

/-! # Spatial differentiability of the physical metric at the limiting path -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


variable {Ω : Set (Chart (Space X))} {r : Chart (Space X) → Raw (Space X)}
variable {B : Chart (Space X) → Coefficient X P} {u : Chart (Space X) → Low P}
    {v : Chart (Space X) → High P} {p : Chart (Space X)}
variable {g : Chart (Space X) → Jet (Space X)} (k : Path P)
theorem Spatial.path_deriv (t : Spatial B p) (x : Space X) :
    HasDerivAt (fun l => (B (step p x l)).s (k.ordinary (step p x l)))
      ((B p).ds (k.ordinary p) x) 0 :=
  t.first_s (u:=k.ordinary) (lift_space (k.second _ _)) x

theorem Spatial.physical (t : Spatial B p) (m : Differentiates g p)
    (a : Frame (Space X) ι) (x : Space X) :
    HasDerivAt
      (fun l => ((frame B k.ordinary 0 (step p x l)).coord (g (step p x l))).val)
      (((frame B k.ordinary 0 p).coord (g p)).d x) 0 := by
  apply derive a; intro y; apply derive a; intro z
  simpa only [step_zero] using! product_rule (m.first x) (shear_deriv (t.path_deriv k x) y)
    (shear_deriv (t.path_deriv k x) z)
end Weak

end Ricci5.Kummer.Residual
