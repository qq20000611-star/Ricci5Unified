import Ricci5.KummerMarkJointMetric

/-! # Tensor and horizontal-vector descent across both types of affine overlap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.EHBolt
variable [FlatShape]

theorem switch_affine (v : Spin) (e : p.1 ≠ 0) (i j : C2) :
    affine v (affineChange p) (fderiv ℂ affineChange p i) (fderiv ℂ affineChange p j) =
      affine v p i j := by
  have k : ∀ y, affine v (affineChange p) (fderiv ℂ affineChange p y)
      (fderiv ℂ affineChange p y) = affine v p y y := by
    intro y
    rw [affine_diag,affine_diag]
    unfold metricSquare EHBolt.momentum
    rw [EHMaximum.fibreSquare_change e,energy_change _ _ e]
  rw [(affine_symm v _).polar,(affine_symm v p).polar,←map_add,k,k,k]

theorem switch_field (v w : Spin) (e : p.1 ≠ 0) :
    innerField true v w (affineChange p) = fderiv ℂ affineChange p (innerField false v w p) := by
  rw [innerField,innerField,map_neg,ALE.affineField_change e]

namespace Band
variable (h : Band v) {d : Bool}
include h

theorem leaves (s : p.2 ≠ 0) (e : flatNorm (coverFlat d p) < magnitude v) (i j : C2) :
    affine v (squareCover p) (fderiv ℂ squareCover p i) (fderiv ℂ squareCover p j) =
      marked v (coverFlat d p) (fderiv ℂ (coverFlat d) p i) (fderiv ℂ (coverFlat d) p j) := by
  have k : ∀ y, affine v (squareCover p) (fderiv ℂ squareCover p y) (fderiv ℂ squareCover p y) =
      marked v (coverFlat d p) (fderiv ℂ (coverFlat d) p y) (fderiv ℂ (coverFlat d) p y) := by
    intro y
    rw [affine_diag,marked_diag,h.inner_length e,ALE.affine_energy h.pos s d]
  rw [(affine_symm v _).polar,(marked_symm v _).polar,←map_add,←map_add,k,k,k]

theorem horizontal_lift (e : flatNorm (coverFlat d p) < magnitude v) (w : Spin) :
    ∃ z, fderiv ℂ squareCover p z = innerField d v w (squareCover p) ∧
      fderiv ℂ (coverFlat d) p z = generator v w (coverFlat d p) :=
  ⟨-ALE.lifted d (magnitude v) (spin v w) p, by rw [map_neg,ALE.lifted_square,innerField],
    by rw [map_neg,ALE.lifted_flat,h.inner_generator e]⟩

end Band

end Ricci5.Mark
