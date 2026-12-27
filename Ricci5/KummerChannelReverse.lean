import Ricci5.KummerLocalCoordsCanonical

/-! # A local heat frame and its inverse both admit parabolic second derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Channel

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open LocalCoords Matrix
variable (r : Sheet T α φ ψ D R)
include r

theorem restrict {S : Set Y} (s : IsOpen S) (h : S ⊆ D) :
    Sheet T α φ ψ S (R ∩ moveTo ψ ⁻¹' S) := by
  have e : IsOpen (R ∩ moveTo ψ ⁻¹' S) := r.inverse.continuousOn.isOpen_inter_preimage
    r.target.openSet s
  refine ⟨restrict_interior r.source s h,restrict_interior r.target e inter_subset_left,
    ?_,fun _ u => u.2,fun _ u => r.left (h u),fun _ u => r.right u.1,
    fun i z u => r.smooth i z (h u),r.inverse.mono inter_subset_left,fun z u => r.basis z (h u)⟩
  intro z u
  exact ⟨r.forward (h u),show moveTo ψ (moveTo φ z) ∈ S by rwa [r.left (h u)]⟩

theorem inverse_matrix (u : z ∈ D) :
    mat (jacobian ψ (moveTo φ z)) * mat (jacobian φ z) = 1 := by
  ext i j
  have e := r.pull_ds (F:=coord i) (fun _ _ => coord_second r.source.frac r.source.positive i) u j
  rw [coord_ds] at e
  rw [Matrix.one_apply]
  exact e.symm

theorem reverse : Sheet T α ψ φ R D := by
  refine ⟨r.target,r.source,r.backward,r.forward,r.right,r.left,?_,?_,?_⟩
  · intro i
    exact r.transfer (F:=coord i) (fun _ _ => coord_second r.source.frac r.source.positive i)
  · exact fun y v => (r.move v).c.contDiffWithinAt
  intro y v
  have e := inverse_matrix r (r.backward v)
  rw [r.right v] at e
  have d := congrArg Matrix.det e
  rw [det_mul,det_one] at d
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro g
  simp [g] at d

end Ricci5.Channel
