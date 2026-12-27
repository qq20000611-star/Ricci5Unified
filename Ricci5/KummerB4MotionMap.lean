import Ricci5.KummerB4Multiply

/-! # Applying fixed tensors to material fields -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {J U I : Type*} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [MeasurableSpace U]
open MeasureTheory
variable {μ : Measure U} {r t : J → ℝ → J}
def Field.linear (L : Lin E F) (f : Field J U E) : Field J U F where
  val j x := L (f.val j x)
  time j x := L (f.time j x)
  axial j x := L (f.axial j x)
  square j x := L (f.square j x)

variable {f h : J → U → E}
theorem Along.linear (L : Lin E F) (a : Along μ r f) : Along μ r (fun j x => L (f j x)) := by
  refine ⟨fun j => L.continuous.comp_aestronglyMeasurable (a.meas j),fun j => ?_⟩
  obtain ⟨M,p,k⟩ := a.bound j
  exact ⟨‖L‖*M,mul_nonneg (norm_nonneg _) p,k.mono fun _ m x =>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (m x) (norm_nonneg _))⟩

theorem Vary.linear (L : Lin E F) (a : Vary μ r f h) :
    Vary μ r (fun j x => L (f j x)) (fun j x => L (h j x)) :=
  ⟨a.base.linear L,a.tangent.linear L,a.origin,fun j =>
    (a.derivative j).mono fun t d x => L.hasFDerivAt.comp_hasDerivAt t (d x)⟩

theorem Motion.linear (L : Lin E F) {e : Field J U E} (a : Motion μ t r e) :
    Motion μ t r (e.linear L) :=
  ⟨a.time.linear L,a.axial.linear L,a.square.linear L⟩
end Testing

end Ricci5.Kummer.Residual
