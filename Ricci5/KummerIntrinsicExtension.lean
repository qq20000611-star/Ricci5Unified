import Ricci5.KummerIntrinsicBootstrap

/-! # Affine extension in the axial variable with a prescribed transverse slice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

def extend (F : Space5 → Space5) (z : ℝ) (u : Space4) (y : Space5) : Space5 :=
  F (insertSlice z (tailCov y)) + (y 0-z) • fun p => jac F (insertSlice z u) p 0

theorem extend_slice (F : Space5 → Space5) (z : ℝ) (u v : Space4) :
    extend F z u (insertSlice z v) = F (insertSlice z v) := by
  unfold extend
  rw [show tailCov (insertSlice z v) = v from rfl]
  simp [insertSlice]

theorem Low.extension (c : Low g h F (insertSlice z u)) (b : Tangential g z u) :
    ContDiffAt ℝ 3 (extend F z u) (insertSlice z u) := by
  have d : ContDiffAt ℝ 3 (tailCov (d:=4)) (insertSlice z u) := by
    apply contDiffAt_pi.mpr
    intro i
    exact (contDiff_apply ℝ ℝ i.succ).contDiffAt
  exact ((c.fibre b).comp (insertSlice z u) d).add
    ((((contDiff_apply ℝ ℝ (0:Index5)).contDiffAt).sub contDiffAt_const).smul contDiffAt_const)

theorem jac_slice (p : Index5) (i : Fin 4)
    (d : DifferentiableAt ℝ F (insertSlice z u)) (e : DifferentiableAt ℝ P (insertSlice z u))
    (a : ∀ v, F (insertSlice z v) = P (insertSlice z v)) :
    jac F (insertSlice z u) p i.succ = jac P (insertSlice z u) p i.succ := by
  unfold jac
  rw [← partial_slice (differentiableAt_pi.mp d p),
      ← partial_slice (differentiableAt_pi.mp e p)]
  simp_rw [a]

theorem extend_axial (p : Index5) (d : DifferentiableAt ℝ (extend F z u) (insertSlice z u)) :
    jac (extend F z u) (insertSlice z u) p 0 = jac F (insertSlice z u) p 0 := by
  let v := insertSlice z u
  let r := (Pi.single (0:Index5) (1:ℝ) : Space5)
  have k : HasDerivAt (fun t : ℝ => extend F z u (v+t • r) p)
      (jac (extend F z u) v p 0) 0 :=
    (differentiableAt_pi.mp d p).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((((hasDerivAt_id (0:ℝ)).smul_const r).const_add v).congr_deriv
        (one_smul ℝ _)) (by simp [v])
  have e (t : ℝ) : extend F z u (v+t • r) p = F v p + t * jac F v p 0 := by
    have j : tailCov (v+t • r) = u := by
      ext i
      simp [tailCov,v,r,insertSlice]
    unfold extend
    rw [j]
    simp [v,insertSlice,r]
  simp_rw [e] at k
  exact k.unique (by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (jac F v p 0)).const_add
    (F v p)))

end Ricci5.Intrinsic
