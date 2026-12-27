import Ricci5.KummerFoliationExact
import Ricci5.KummerALEAxial

/-! # Converting material derivatives to the Euler matrix notation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

def mat (M : Form Space4) : Mat4 := Matrix.of fun i j => M (unit i) (unit j)

theorem recover (M : Form Space4) : form (mat M) = M := by
  apply Spatial.ext
  intro i
  apply Spatial.ext
  intro j
  rw [Spatial.entry]; rfl

theorem recover_mat (M : Mat4) : mat (form M) = M := by
  funext i j
  exact Spatial.entry _ _ _

def entries (H : Space Space4 → Form Space4) (t : ℝ) (x : Space4) := mat (H (t,x))

theorem along_axis (d : DifferentiableAt ℝ H p) (i j : Fin 4) :
    deriv (fun s => entries H s p.2 i j) p.1 = fderiv ℝ H p axis (unit i) (unit j) := by
  have h : HasDerivAt (fun t => (t,p.2)) axis p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (evald (evald (d.hasFDerivAt.comp_hasDerivAt _ h) (unit i)) (unit j)).deriv

theorem along_space (d : DifferentiableAt ℝ H p) (W : Space Space4 → Space4) (i j : Fin 4) :
    ALE.along (entries H p.1) (leaf W p.1) p.2 i j =
      fderiv ℝ H p (up (W p)) (unit i) (unit j) := by
  have e : DifferentiableAt ℝ (form ∘ entries H p.1) p.2 := by
    simp only [Function.comp_def,entries,recover]
    exact d.comp p.2 (f:=fun y => (p.1,y)) (inc p).differentiableAt
  have l := Spatial.derivative e (W p) i j
  conv_lhs at l =>
    simp only [Function.comp_def,entries,recover]
  rw [←along d]
  refine Eq.trans ?_ l.symm
  rw [←Spatial.expand (W p),map_sum]
  simp only [ALE.along,Matrix.sum_apply,Matrix.smul_apply,ALE.gradient,LocalMetric.partialDeriv,map_smul]
  rfl

end Ricci5.Foliation
