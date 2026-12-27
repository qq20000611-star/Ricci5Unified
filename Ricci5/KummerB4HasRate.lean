import Ricci5.KummerB4Current
import Ricci5.KummerB4Derivatives
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Ordinary derivatives needed before taking the weak limit -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


abbrev Chart (V : Type*) := ℝ × V

def step (p : Chart V) (x : V) := ray p (0,x)
def tick (p : Chart V) := ray p (1,0)
omit [FiniteDimensional ℝ V] in
@[simp] theorem step_zero (p : Chart V) (x : V) : step p x 0 = p := ray_zero _ _
omit [FiniteDimensional ℝ V] in
@[simp] theorem tick_zero (p : Chart V) : tick p 0 = p := ray_zero _ _

structure HasRate (r : Chart V → Value V) (d : Chart V → Rate V) (p : Chart V) : Prop where
  time : ∀ x y, HasDerivAt (fun t => (r (tick p t)).metric x y) ((d p).dt x y) 0
  space : ∀ v, HasDerivAt (fun t => (r (step p v t)).metric) ((r p).grad v) 0
  connection : ∀ v x, HasDerivAt (fun t => (r (step p v t)).conn x) ((d p).dc v x) 0
  vector : ∀ v, HasDerivAt (fun t => (r (step p v t)).drift) ((d p).dw v) 0
  speed : ∀ v, HasDerivAt (fun t => (r (step p v t)).lapse) 0 0

variable {r : Chart V → Value V} {d : Chart V → Rate V} {p : Chart V}
namespace HasRate
variable (a : Frame V ι) (x y : V) (h : HasRate r d p)
include h

omit [FiniteDimensional ℝ V] in
theorem x_flux :
    HasDerivAt (fun t => (r (step p x t)).metric (r (step p x t)).drift y)
      ((r p).grad x (r p).drift y+(r p).metric ((d p).dw x) y) 0 := by
  simpa only [step_zero,add_apply] using! evald ((h.space x).clm_apply (h.vector x)) y

omit [FiniteDimensional ℝ V] in
theorem y_flux :
    HasDerivAt (fun t => (r (step p y t)).metric x (r (step p y t)).drift)
      ((r p).grad y x (r p).drift+(r p).metric x ((d p).dw y)) 0 := by
  simpa only [step_zero] using! (evald (h.space y) x).clm_apply (h.vector y)

omit [FiniteDimensional ℝ V] in
theorem con (v z : V) (l : Dual V) : HasDerivAt
    (fun t => l ((r (step p v t)).conn z y)) (l ((d p).dc v z y)) 0 :=
  l.hasFDerivAt.comp_hasDerivAt 0 (evald (h.connection v z) y)

omit [FiniteDimensional ℝ V] in
theorem twice (v : V) : HasDerivAt (fun t => 2*(r (step p v t)).lapse) 0 0 := by
  simpa using! (h.speed v).const_mul 2
end HasRate
end Weak

end Ricci5.Kummer.Residual
