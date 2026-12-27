import Ricci5.KummerB4Moment

/-! # Product rule for the material fields along both coordinate paths -/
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
variable {f h u v : J → U → E} {A B : J → U → Lin E F}
omit [NormedSpace ℝ E] in
theorem Along.add (a : Along μ r f) (b : Along μ r h) :
    Along μ r (fun j x => f j x + h j x) := by
  refine ⟨fun j => (a.meas j).add (b.meas j),fun j => ?_⟩
  obtain ⟨M,p,k⟩ := a.bound j
  obtain ⟨N,q,l⟩ := b.bound j
  exact ⟨M+N,add_nonneg p q,(k.and l).mono fun s t x =>
    (norm_add_le _ _).trans (add_le_add (t.1 x) (t.2 x))⟩

theorem Along.act (a : Along μ r A) (b : Along μ r f) :
    Along μ r (fun j x => A j x (f j x)) := by
  refine ⟨fun j => ?_,fun j => ?_⟩
  · exact (show Continuous (fun z : Lin E F × E => z.1 z.2) by fun_prop).comp_aestronglyMeasurable
      ((a.meas j).prodMk (b.meas j))
  obtain ⟨M,p,k⟩ := a.bound j
  obtain ⟨N,q,l⟩ := b.bound j
  exact ⟨M*N,mul_nonneg p q,(k.and l).mono fun s t x =>
    ((A _ x).le_opNorm _).trans (mul_le_mul (t.1 x) (t.2 x) (norm_nonneg _) p)⟩

theorem Vary.add (a : Vary μ r f u) (b : Vary μ r h v) :
    Vary μ r (fun j x => f j x + h j x) (fun j x => u j x + v j x) :=
  ⟨a.base.add b.base,a.tangent.add b.tangent,a.origin,fun j =>
    ((a.derivative j).and (b.derivative j)).mono fun _ d x => (d.1 x).add (d.2 x)⟩

theorem Vary.act (a : Vary μ r A B) (b : Vary μ r f u) :
    Vary μ r (fun j x => A j x (f j x)) (fun j x => B j x (f j x) + A j x (u j x)) :=
  ⟨a.base.act b.base,(a.tangent.act b.base).add (a.base.act b.tangent),a.origin,fun j =>
    ((a.derivative j).and (b.derivative j)).mono fun _ d x => (d.1 x).clm_apply (d.2 x)⟩

def Field.apply (A : Field J U (Lin E F)) (f : Field J U E) : Field J U F where
  val j x := A.val j x (f.val j x)
  time j x := A.time j x (f.val j x) + A.val j x (f.time j x)
  axial j x := A.axial j x (f.val j x) + A.val j x (f.axial j x)
  square j x := (A.square j x (f.val j x) + A.axial j x (f.axial j x)) +
    (A.axial j x (f.axial j x) + A.val j x (f.square j x))

theorem Motion.apply {A : Field J U (Lin E F)} {f : Field J U E}
    (a : Motion μ t r A) (b : Motion μ t r f) : Motion μ t r (A.apply f) :=
  ⟨a.time.act b.time,a.axial.act b.axial,(a.square.act b.axial).add (a.axial.act b.square)⟩
end Testing

end Ricci5.Kummer.Residual
