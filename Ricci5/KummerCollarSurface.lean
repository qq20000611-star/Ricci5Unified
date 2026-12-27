import Ricci5.KummerCollarGuide

/-! # The ALE metric and horizontal lift with independent turning radius -/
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

def leaf (v n : Spin) (x : C2) : Tensor :=
  let L := fderiv ℝ (back n) x
  Kummer.Residual.bundle (fun j => (cone (magnitude v) (back n x) (L j)).comp L)
    (by intro y z; apply ContinuousLinearMap.ext; intro d; simp)
    (by intro r z; apply ContinuousLinearMap.ext; intro d; simp)

def horizontalField (v n : Spin) (D : Spin →L[ℝ] Spin) (w : Spin) (x : C2) :=
  arm n (D w) (back n x) -
    fderiv ℝ (go n) (back n x) (ALE.coverShift (magnitude v) (spin v w) (back n x))

def shift (v n : Spin) (D : Spin →L[ℝ] Spin) (x : C2) : Spin →L[ℝ] C2 :=
  Kummer.Residual.bundle (fun w => horizontalField v n D w x)
    (by intro a b; simp only [horizontalField,arm,map_add,spin_add,cover_add]; abel)
    (by intro r a; simp only [horizontalField,arm,map_smul,spin_smul,cover_smul,smul_sub])

theorem leaf_apply (v n : Spin) (x i j : C2) : leaf v n x i j =
    cone (magnitude v) (back n x) (fderiv ℝ (back n) x i) (fderiv ℝ (back n) x j) := rfl

theorem leaf_diag (v n : Spin) (x j : C2) : leaf v n x j j =
    ALE.uncutEnergy (magnitude v) (back n x) (fderiv ℝ (back n) x j) := by
  rw [leaf_apply,cone_diag]

theorem leaf_symm (v n : Spin) (x : C2) : Symm (leaf v n x) := by
  intro i j
  rw [leaf_apply,leaf_apply]
  exact bil_symm _ _ _

theorem leaf_pos (h : Band v) (k : Band n) (d : 0 < flatNorm x) : Positive (leaf v n x) := by
  intro j p
  rw [leaf_apply]
  apply cone_positive h.pos (by rwa [k.back_mass])
  intro e
  apply p
  rw [←k.go_back x j,e,map_zero]

end Ricci5.Collar
