import Ricci5.KummerB4WeakFamily

/-! # Reading the unique weak tensor on a parabolic mesh -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I J K M : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {a : Frame X ι} {z : J → Zone}

namespace Mesh
variable {g : Mesh I J} {D : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Transfer z K E (Form (Space X))} {R P : J → Form (Space X)} {S : K → E}
    {o : Box I X} {C : I → ℝ}
variable {h : Points I → Physical X}
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace X] [BorelSpace X] {ν : MeasureTheory.Measure (Weak.Chart (Space X))}
  [ν.IsAddHaarMeasure] {sites : J → Weak.Site X N}


theorem distributional_evaluation (b : o.Data g.d g.p C) (t : o.Sound g.d)
    (u : ∀ i, (h i).Scaled (g.p i.1).s o i)
    (weak : Weak.Represents a ν sites R)
    (readings : ∀ i, (sites (g.point i)).Reads (h i))
    (p : ∀ i x y, P (g.point i) x y = (h i).heat a x y)
    (v : ∀ i, o.χ i = (z (g.point i)).χ) : Evaluation g a z o C R P :=
  physical_evaluation b t u (by
    rw [weak.eq]
    exact fun i => (sites _).combined a (readings i)) p v

end Mesh

end Ricci5.Kummer.Residual
