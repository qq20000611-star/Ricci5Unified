import Ricci5.EguchiHansonRoughHeat
import Ricci5.EguchiHansonScalarBlock
import Ricci5.EguchiHansonPointObservation
import Ricci5.CapFullNorm
import Ricci5.CapScaleReduction

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All four blocks at an observation in the ancient complete core.
The affine chart and angular chart need only describe the same marked
norm. No angular frame is required at the exceptional sphere. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

open Ricci5.Kummer
open Ricci5.Kummer.EHMaximum (Quantity FormField ScalarBlock RoughHeat EndPower squareForm)

structure AncientBlocks (h1 : (0:ℝ)<1) (c z : ℝ) where
  axial : Quantity
  trace : Quantity
  mixed : FormField
  tensor : PointHeat h1 c 0
  hh : ScalarBlock 1 c 0 axial
  tr : ScalarBlock 1 c 0 trace
  one : RoughHeat h1 c 0 mixed
  endBound : EndPower 0 (squareForm h1 mixed)
  σ : ℝ
  C : ℝ
  estimates : tensor.Estimates σ C
  bounded : tensor.Bounded
  Q : Fin 3 → Coeff
  U : Fin 3 → Family
  B : Fin 3 → Family
  rep : tensor.val 0 z=assemble Q
  compactified : ∀ i, CompactPair 1 (Q i) (U i) (B i)
  tests : PhysicalTests h1
  moments : PhysicalLimit tests (tensor.val 0 z)
  norm : ℝ × Angle → ℝ
  continuous : ContinuousOn norm strip
  agrees : ∀ x : OpenChart, norm x.val=‖tensor.val 0 z x‖

variable {h1 : (0:ℝ)<1} {z : ℝ}

namespace AncientBlocks

theorem vanish (b : AncientBlocks h1 c z) (hc : 0<c) :
    (∀ t≤0, ∀ y i p, b.axial t y i p=0) ∧
    (∀ t≤0, ∀ y i p, b.trace t y i p=0) ∧
    (∀ t≤0, ∀ y i p, squareForm h1 b.mixed t y i p=0) ∧
    (∀ t≤0, ∀ y, b.tensor.val t y=0) ∧
    (∀ x∈strip, ModelValue (b.norm x)) :=
  ⟨b.hh.zero h1 hc.le,b.tr.zero h1 hc.le,
    b.one.zero_square hc.le b.endBound.upper b.endBound.vanish,
    b.moments.point_rigidity hc b.estimates b.bounded b.rep b.compactified
      b.continuous b.agrees⟩

/-- Components of a product tensor in an orthonormal frame. The
normal-normal entry, the mixed norm, the vertical trace and the norm
of its trace-free part are related to the four geometric fields. -/
structure Mark (b : AncientBlocks h1 c z) where
  i : Bool
  p : CanonicalForm.C2
  x : ℝ × Angle
  mem : x∈strip
  v : Fin 4 → ℝ
  A : Matrix (Fin 4) (Fin 4) ℝ
  symm : Aᵀ=A
  mixed : ∑ j,v j^2=squareForm h1 b.mixed 0 z i p
  tr : Matrix.trace A=b.trace 0 z i p
  tensor : matrixSquare (centre A)=b.norm x^2

variable {b : AncientBlocks h1 c z}

def Mark.matrix (m : Mark b) := fullMatrix (b.axial 0 z m.i m.p) m.v m.A

theorem Mark.square_zero (m : Mark b) (hc : 0<c) : matrixSquare m.matrix=0 := by
  obtain ⟨h,g,r,_,k⟩ := b.vanish hc
  rw [matrix,norm_decomposition,m.mixed,m.tr,m.tensor,h 0 le_rfl,g 0 le_rfl,
    r 0 le_rfl,(k m.x m.mem).zero]
  norm_num

theorem Mark.model (m : Mark b) (hc : 0<c) :
    ModelValue (Real.sqrt (matrixSquare m.matrix)) := by
  have k := (b.vanish hc).2.2.2.2 m.x m.mem
  rw [m.square_zero hc,Real.sqrt_zero,←k.zero]
  exact k

theorem Mark.observation (m : Mark b) (hc : 0<c) {v : ℕ → ℝ} {d : ℝ}
    (converges : Tendsto v atTop (𝓝 (d*Real.sqrt (matrixSquare m.matrix)))) :
    Observation v :=
  .limit _ d (m.model hc) converges

end AncientBlocks

end Ricci5.EguchiHanson.Link
