import Ricci5.KummerB4SpatialRates

/-! # Classical coordinate data give all the directional derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


namespace Raw
structure Regular (r : Chart V → Raw V) (p : Chart V) : Prop where
  reference : Realizes (fun y => (r y).back) (fun y => (r y).refInv) p
  physical : Realizes (fun y => (r y).g) (fun y => (r y).b) p
  time : ∀ x y, HasDerivAt (fun l => (r (tick p l)).g.val x y) ((r p).dt x y) 0
  drift : ∀ v, HasDerivAt (fun l => (r (step p v l)).u) ((r p).du v) 0
  speed : ∀ v, HasDerivAt (fun l => (r (step p v l)).k) 0 0

variable {r : Chart V → Raw V} {p : Chart V}
theorem Regular.direction (e : Regular r p) (a : Frame V ι) :
    HasRate (fun y => (r y).first a) (fun y => (r y).rate a) p := by
  refine ⟨e.time,e.physical.first,e.physical.connection,fun x => ?_,e.speed⟩
  have z := (e.drift x).add ((e.speed x).smul (e.physical.trace e.reference a x))
  simpa only [step_zero,zero_smul,add_zero] using! z
end Raw
end Weak

end Ricci5.Kummer.Residual
