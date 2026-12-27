import Ricci5.KummerCapWriteEquality

/-! # Identification of the affine insertion with the exact ALE multiplier -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open EguchiHanson EguchiHanson.AngularForms EguchiHanson.AngularForms.FrameJet
open ALE (fromEuler eulerJac)
open BoltFrame (material point)
variable {x : Space4} (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem stationary (u : Spin) :
    material (emission a u) (fromEuler a x) = ALE.trimmed a u (fromEuler a x) := by
  have e : Function.Surjective (fderiv ℝ (fromEuler a) x) :=
    (Spatial.equiv _ (Spatial.jac_inj ha hx)).surjective
  have l : Mark.Symm (Spatial.form (material (emission a u) (fromEuler a x))) := by
    intro i j
    rw [BoltFrame.material_at,BoltFrame.material_at,symmetric _ _ _ _]
  have r : Mark.Symm (Spatial.form (ALE.trimmed a u (fromEuler a x))) := by
    intro i j
    obtain ⟨i,rfl⟩ := e i
    obtain ⟨j,rfl⟩ := e j
    exact pull_symm ha hx u i j
  have k (i : Space4) : Spatial.form (material (emission a u) (fromEuler a x)) i i =
      Spatial.form (ALE.trimmed a u (fromEuler a x)) i i := by
    obtain ⟨i,rfl⟩ := e i
    exact pull ha hx u i
  ext i j
  exact (Spatial.entry _ i j).symm.trans ((l.polar _ _).trans (by
    rw [k,k,k,← r.polar,Spatial.entry]))

omit ha hx in
theorem realize (h : Mark.Band v) (u : Spin) (m : x ∈ chart 0) :
    material (put v u) x = ALE.inject v u x := by
  have a : 0 < radius v := h.scale_pos
  simpa only [ALE.from_to _ m] using! stationary a (ALE.to_mem a m) (axes v u)

end Ricci5.CapWrite
