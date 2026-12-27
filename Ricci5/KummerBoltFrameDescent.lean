import Ricci5.KummerFoliationEntries
import Ricci5.KummerBoltFrameMap
import Ricci5.KummerBoltFrameRegular

/-! # Tensors that descend on the two affine charts and their material representation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

variable {F : Probe} {j : Fin 4}

open Kummer.Residual
variable {H : Bool → C2 → Form C2} {A : C2 → Form C2} {ξ : ALE.Spin}
  {Q : Space4 → Mat4}

def Match (H : Bool → C2 → Form C2) : Prop :=
  ∀ p : C2, p.1 ≠ 0 → ∀ i j,
    H true (affineChange p) (fderiv ℂ affineChange p i) (fderiv ℂ affineChange p j) = H false p i j

def material (H : Bool → C2 → Form C2) (x : Space4) : Mat4 :=
  let j := fderiv ℝ (point false) x
  Foliation.mat ((H false (point false x)).bilinearComp j j)

theorem material_at (H : Bool → C2 → Form C2) (x u v : Space4) :
    Spatial.form (material H x) u v =
      H false (point false x) (fderiv ℝ (point false) x u) (fderiv ℝ (point false) x v) := by
  rw [material,Foliation.recover]
  rfl

theorem material_smooth (f : ContDiff ℝ 2 (H false)) (m : x ∈ chart 0) :
    ContDiffAt ℝ 2 (Spatial.form ∘ material H) x := by
  have s := smooth_point (den_pos m false).ne'
  have j : ContDiffAt ℝ 2 (fderiv ℝ (point false)) x := s.fderiv_right (by simp)
  apply Mark.linear_smooth
  intro v
  apply Mark.linear_smooth
  intro w
  simp only [Function.comp_apply,material_at]
  exact (((f.contDiffAt.comp x (s.of_le (by simp))).clm_apply
    (j.clm_apply contDiffAt_const)).clm_apply (j.clm_apply contDiffAt_const))

variable [FlatShape]

theorem Match.vector_eq (e : Match H) (h : x ∈ chart 0) (d : Bool) (r : ℝ) (u v : Space4) :
    H d (point d x) (vector d r x u) (vector d r x v) =
      H false (point false x) (vector false r x u) (vector false r x v) := by
  cases d
  · rfl
  rw [switch_vector h,switch_vector h,switch h,e _ (first_ne h)]

theorem affine_match (ξ : ALE.Spin) : Match (fun _ => Mark.affine ξ) :=
  fun _ hp _ _ => Mark.switch_affine ξ hp _ _

end Ricci5.BoltFrame
