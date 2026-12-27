import Ricci5.KummerHeatChangeNeighborhood

/-! # Local parabolic charts from a frame of heat solutions -/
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

theorem exists_sheet (o : Interior T α D) (h : ∀ i, high T α D (φ i)) (x : z ∈ D)
    (u : Bochner.invertible (jacobian φ z)) :
    ∃ S R ψ, z ∈ S ∧ S ⊆ D ∧ Sheet T α φ ψ S R := by
  obtain ⟨ψ,c,l,r⟩ := local_inverse (map_c o h x) u
  obtain ⟨V,v,a,n⟩ := mem_nhds_iff.mp ((o.openSet.eventually_mem x).and
    ((basis_near o h x u).and l))
  have m : ∀ᶠ y in 𝓝 (moveTo φ z), moveTo ψ y ∈ V :=
    c.continuousAt.eventually (a.eventually_mem (by rwa [l.self_of_nhds]))
  obtain ⟨R,g,b,y⟩ := mem_nhds_iff.mp (m.and (r.and (c.eventually (by simp))))
  have vr : ∀ y ∈ R, moveTo ψ y ∈ V := fun y t => (g t).1
  have d : V ⊆ D := fun _ j => (v j).1
  have j : ∀ y ∈ R, moveTo ψ y ∈ D := fun y e => d (vr y e)
  have t : Interior T α R := ⟨b,fun y e => by have w := o.slabSet (j y e); exact w,o.positive,
    fun y e => o.after (moveTo ψ y) (j y e),o.frac⟩
  have f : ContinuousOn (moveTo φ) V :=
    fun _ e => (map_c o h (d e)).c.continuousAt.continuousWithinAt
  let S := V ∩ moveTo φ ⁻¹' R
  have e : IsOpen S := f.isOpen_inter_preimage a b
  have i : S ⊆ D := inter_subset_left.trans d
  refine ⟨S,R,ψ,⟨n,y⟩,i,restrict_interior o e i,t,fun _ m => m.2,?_,
    fun _ m => (v m.1).2.2,fun _ m => (g m).2.1,
    fun j y p => h j y (i p),
    fun _ m => (g m).2.2.contDiffWithinAt,fun _ m => (v m.1).2.1⟩
  intro y k
  exact ⟨vr y k,show moveTo φ (moveTo ψ y) ∈ R by rwa [(g k).2.1]⟩

end Ricci5.HeatChange
