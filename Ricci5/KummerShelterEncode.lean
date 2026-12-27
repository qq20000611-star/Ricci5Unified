import Ricci5.KummerShelterSound
import Ricci5.KummerCollarSquare

/-! # Identification of the uncut cone with an affine sheet -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

open Collar
variable {z : C2}

theorem onto (m : z.2 ≠ 0) (d : Bool) :
    Function.Surjective (fderiv ℂ (coverFlat d) z) := by
  have a : Function.Injective (fderiv ℂ squareCover z) :=
    (LinearMap.injective_iff_surjective (f:=(fderiv ℂ squareCover z).toLinearMap)).mpr
      (onto_square m)
  apply (LinearMap.injective_iff_surjective (f:=(fderiv ℂ (coverFlat d) z).toLinearMap)).mp
  intro y t e
  apply a
  rw [←cover_diff d m,←cover_diff d m]
  exact congrArg (fderiv ℝ (encodeFlat d) (coverFlat d z)) e

theorem tensor (h : Band v) (m : lead d q ≠ 0) (i j : C2) :
    cone (magnitude v) q i j =
      affine v (encodeFlat d q) (fderiv ℝ (encodeFlat d) q i) (fderiv ℝ (encodeFlat d) q j) := by
  let z := ((encodeFlat d q).1,lead d q)
  have a : z.2 ≠ 0 := m
  have g : coverFlat d z = q := (cover_pair _ _).trans (to_pair m)
  have k (y : C2) : cone (magnitude v) q y y =
      affine v (encodeFlat d q) (fderiv ℝ (encodeFlat d) q y) (fderiv ℝ (encodeFlat d) q y) := by
    obtain ⟨y,rfl⟩ := onto a d y
    rw [←g,cover_encode d a,cover_diff d a,affine_diag,cone_diag,ALE.affine_energy h.pos a]
  rw [(Twisted.cone_symm _ _).polar,(affine_symm _ _).polar,←map_add,k,k,k]

theorem velocity (d : Bool) (v w : Spin) (m : lead d q ≠ 0) :
    fderiv ℝ (encodeFlat d) q (lift 1 v q w) = innerMap' d v (encodeFlat d q) w := by
  let z := ((encodeFlat d q).1,lead d q)
  have a : z.2 ≠ 0 := m
  have g : coverFlat d z = q := (cover_pair _ _).trans (to_pair m)
  change fderiv ℝ _ q (-ALE.coverShift (1*magnitude v) (spin v w) q) = _
  rw [one_mul,←g,cover_encode d a,map_neg,←ALE.lifted_flat,cover_diff d a,ALE.lifted_square]
  rfl

end Ricci5.Shelter
