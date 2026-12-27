import Ricci5.KummerHeatChangeClassical

/-! # Transition functions in the atlas of scalar heat coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

variable {I : Type*} [Fintype I] {ξ : I → Field} {b : Ix → Field} {Z : I → Ix → Field}
  {m : Ix → Ix → Field}

theorem restrict_interior (o : Interior T α D) {S : Set Y} (u : IsOpen S) (v : S ⊆ D) :
    Interior T α S :=
  ⟨u,v.trans o.slabSet,o.positive,fun y m => o.after y (v m),o.frac⟩

namespace RegularChart
variable (r : RegularChart T α q b Z ξ m φ ψ D R)
include r

theorem restrict {S : Set Y} (s : IsOpen S) (h : S ⊆ D) :
    RegularChart T α q b Z ξ m φ ψ S (R ∩ moveTo ψ ⁻¹' S) := by
  have e : IsOpen (R ∩ moveTo ψ ⁻¹' S) := r.inverse.continuousOn.isOpen_inter_preimage
    r.target.openSet s
  refine ⟨⟨restrict_interior r.source s h,restrict_interior r.target e inter_subset_left,
    ?_,fun _ u => u.2,fun _ u => r.left (h u),fun _ u => r.right u.1,
    fun i z u => r.smooth i z (h u),r.inverse.mono inter_subset_left,
    fun z u => r.basis z (h u)⟩,fun z u => r.metric z (h u)⟩
  intro z u
  exact ⟨r.forward (h u),show moveTo ψ (moveTo φ z) ∈ S by rwa [r.left (h u)]⟩

theorem heat_smooth (h : ∀ z ∈ D, Heat T α q b Z ξ F z) :
    ContDiffOn ℝ ∞ (F ∘ moveTo ψ) R := by
  have d : high T α D F := fun z u => (h z u).1
  refine r.target.smoothing (q:=pullOp q φ ψ) (G:=fun _ => 0) r.positive
    r.smooth_symbol (r.transfer d) contDiffOn_const ?_
  intro y u
  have v := r.backward u
  have e := r.transform d v
  rw [r.right u,driving,(h _ v).2,sub_self] at e
  exact e

theorem transition {θ : Ix → Field} {S : Set Y} (s : IsOpen S) (w : S ⊆ D)
    (h : ∀ i, ∀ z ∈ S, Heat T α q b Z ξ (θ i) z) :
    ContDiffOn ℝ ∞ (moveTo θ ∘ moveTo ψ) (R ∩ moveTo ψ ⁻¹' S) :=
  contDiffOn_fst.prodMk ((contDiffOn_piLp 2).mpr fun i => (r.restrict s w).heat_smooth (h i))

end RegularChart

end Ricci5.HeatChange
