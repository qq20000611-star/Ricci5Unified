import Ricci5.KummerCollarInner

/-! # Mixed cap and flat overlaps of the enlarged inner model -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

open Kummer.EHBolt
variable (h : Band v) {d : Bool} (s : 0 < S)
  (k : flatNorm (coverFlat d p) ≤ S) (e : flatNorm (coverFlat d p) < 64 * scale v)
include h s k e

theorem leaves (a : p.2 ≠ 0) (i j : C2) :
    affine v (squareCover p) (fderiv ℂ squareCover p i) (fderiv ℂ squareCover p j) =
      metric S v (coverFlat d p) (fderiv ℂ (coverFlat d) p i) (fderiv ℂ (coverFlat d) p j) := by
  have f : ∀ y, affine v (squareCover p) (fderiv ℂ squareCover p y) (fderiv ℂ squareCover p y) =
      metric S v (coverFlat d p) (fderiv ℂ (coverFlat d) p y) (fderiv ℂ (coverFlat d) p y) := by
    intro y
    rw [affine_diag,(still h s k e).1,cone_diag,ALE.affine_energy h.pos a d]
  rw [(affine_symm v _).polar,(symmetric S v _).polar,←map_add,←map_add,f,f,f]

theorem lifts (w : Spin) :
    ∃ z, fderiv ℂ squareCover p z = innerMap' d v (squareCover p) w ∧
      fderiv ℂ (coverFlat d) p z = liftMap S v (coverFlat d p) w := by
  refine ⟨-ALE.lifted d (magnitude v) (spin v w) p,?_,?_⟩
  · rw [map_neg,ALE.lifted_square]; rfl
  · rw [map_neg,ALE.lifted_flat,(still h s k e).2]

end Ricci5.Collar
