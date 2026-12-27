import Ricci5.KummerB4FrameRates
import Ricci5.KummerB4CoefficientRate

/-! # The true derivatives of the variable shear -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


omit [FiniteDimensional ℝ X] in
theorem shear_deriv {u : ℝ → X} {d : X} (h : HasDerivAt u d 0) (x : Space X) :
    HasDerivAt (fun t => shear (u t) x) (q x • up d) 0 :=
  ((up.hasFDerivAt.comp_hasDerivAt 0 h).const_smul (q x)).const_add x

variable {B : Chart (Space X) → Coefficient X P} {u : Chart (Space X) → Low P}
    {v : Chart (Space X) → High P} {p : Chart (Space X)}
def frame (B : Chart (Space X) → Coefficient X P) (u : Chart (Space X) → Low P)
    (v : Chart (Space X) → High P) (x : Chart (Space X)) := (B x).shift (u x) (v x)

namespace Spatial
variable (l : Spatial B p) (e : Speeds u v p)
include l e

theorem frame_rate : BasisD (fun x => (frame B u v x).raw) p where
  first x y := shear_deriv (l.first_s e.q x) y
  second x y z := (up.hasFDerivAt.comp_hasDerivAt 0 (l.second_s e x y)).const_smul (q z)

theorem moving {g : Chart (Space X) → Jet (Space X)} {T : Form (Space X)}
    (d : HasDerivAt (fun t => (g (tick p t)).val) T 0) (x y : Space X) :
    HasDerivAt (fun t => ((frame B u v (tick p t)).coord (g (tick p t))).val x y)
      ((frame B u v p).rate (g p) T ((B p).st (u p) (v p)) x y) 0 := by
  simpa only [tick_zero] using! product_rule d (shear_deriv (l.time_s e) x) (shear_deriv (l.time_s e) y)
end Spatial
end Weak

end Ricci5.Kummer.Residual
