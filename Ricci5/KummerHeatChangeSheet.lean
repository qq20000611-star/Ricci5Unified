import Ricci5.KummerHeatChangeMap

/-! # A spatially invertible parabolic chart on an open space-time set -/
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

structure Sheet (T α : ℝ) (φ ψ : Ix → Field) (D R : Set Y) : Prop where
  source : Interior T α D
  target : Interior T α R
  forward : MapsTo (moveTo φ) D R
  backward : MapsTo (moveTo ψ) R D
  left : LeftInvOn (moveTo ψ) (moveTo φ) D
  right : LeftInvOn (moveTo φ) (moveTo ψ) R
  smooth : ∀ i, high T α D (φ i)
  inverse : ContDiffOn ℝ 1 (moveTo ψ) R
  basis : ∀ y ∈ D, Bochner.invertible (jacobian φ y)

namespace Sheet
variable (r : Sheet T α φ ψ D R)
include r

theorem move (u : z ∈ D) : MapAt (moveTo φ) z := map_c r.source r.smooth u

theorem back (u : y ∈ R) : MapAt (moveTo ψ) y :=
  ⟨r.inverse.contDiffAt (r.target.openSet.mem_nhds u),Eventually.of_forall fun _ => rfl⟩

theorem pull (F : Field) (u : z ∈ D) : (F ∘ moveTo ψ) ∘ moveTo φ =ᶠ[𝓝 z] F :=
  (r.source.openSet.eventually_mem u).mono fun _ d => congrArg F (r.left d)

theorem push (F : Field) (u : y ∈ R) : (F ∘ moveTo φ) ∘ moveTo ψ =ᶠ[𝓝 y] F :=
  (r.target.openSet.eventually_mem u).mono fun _ d => congrArg F (r.right d)

theorem last (u : z ∈ D) (i : Ix) : SpatialAt (φ i) z :=
  (r.smooth i z u).value.near.self_of_nhdsWithin (r.source.slabSet u)

theorem back_space (u : y ∈ R) (i : Ix) : SpatialAt (ψ i) y := by
  have e := (r.back u).c.differentiableAt one_ne_zero
  have h : DifferentiableAt ℝ (fun t => (y.1,t)) y.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact differentiableAt_euclidean.mp (e.snd.comp y.2 h) i

theorem on_space (h : low T α D F) (u : y ∈ R) : SpatialAt (F ∘ moveTo ψ) y :=
  spatial_chain (r.back_space u) ((h _ (r.backward u)).near.self_of_nhdsWithin
    (r.source.slabSet (r.backward u)))

theorem loc (u : y ∈ R) (h : Local T α (F ∘ moveTo φ) (moveTo ψ y)) :
    Local T α F y :=
  ((r.back u).localComp r.target.frac (slab_mem r.source (r.backward u)) h).congr
    ((r.push F u).filter_mono nhdsWithin_le_nhds)

end Sheet

end Ricci5.HeatChange
