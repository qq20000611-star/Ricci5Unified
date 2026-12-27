import Ricci5.KummerCapWriteStationary
import Ricci5.KummerRelabelDual
import Ricci5.KummerRelabelField

/-! # Identifying the transverse metric on the regular polar chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.EndLocal

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude)
open Kummer.Residual
open ALE (Spin fromEuler)
open EguchiHanson EguchiHanson.AngularForms
open BoltFrame (material point)
variable [FlatShape] {v : Spin} {x y z : Space4} {a r t T S α : ℝ}

theorem diag (k : Mark.Band v) (h : x ∈ chart 0) (j : Space4) :
    Spatial.form (material (fun _ => Mark.affine v) x) j j = Spatial.raw (magnitude v) x j j := by
  have e := ALE.to_mem k.scale_pos h
  have l : Function.Surjective (fderiv ℝ (fromEuler (Mark.scale v)) (ALE.toEuler (Mark.scale v ^ 2) x)) :=
    (Spatial.equiv _ (Spatial.jac_inj k.scale_pos e)).surjective
  obtain ⟨u,rfl⟩ := l j
  conv_lhs => enter [1,1,1,2]; rw [← ALE.from_to (Mark.scale v) h]
  rw [BoltFrame.material_at,BoltFrame.compose k.scale_pos e,BoltFrame.tangent k.scale_pos e,
    BoltFrame.point_north,Mark.affine_diag,Spatial.jac_eq k.scale_pos e]
  have l' := (ALE.pull_metric k.scale_pos e u).symm
  rw [ALE.from_to _ h,k.sq] at l'
  rw [k.sq]
  exact l'

theorem affine (k : Mark.Band v) (h : x ∈ chart 0) (y z : Space4) :
    Mark.affine v (point false x) (fderiv ℝ (point false) x y) (fderiv ℝ (point false) x z) =
      Spatial.raw (magnitude v) x y z := by
  have l : Mark.Symm (Spatial.form (material (fun _ => Mark.affine v) x)) := by
    intro i j
    rw [BoltFrame.material_at,BoltFrame.material_at,Mark.affine_symm]
  have m : Mark.Symm (Spatial.raw (magnitude v) x) := (Spatial.regular_raw k.pos h).sym.self_of_nhds
  have q := l.polar y z
  rw [diag k h,diag k h,diag k h,← m.polar,BoltFrame.material_at] at q
  exact q

theorem tangent_inj (k : Mark.Band v) (h : x ∈ chart 0) :
    Function.Injective (fderiv ℝ (point false) x) := by
  intro y z e
  by_contra n
  have l := (Spatial.regular_raw k.pos h).pos (y-z) (sub_ne_zero.mpr n)
  change 0 < Spatial.raw (magnitude v) x (y-z) (y-z) at l
  rw [←affine k h,map_sub,e,sub_self,map_zero] at l
  exact (lt_irrefl _ l)

end Ricci5.EndLocal
