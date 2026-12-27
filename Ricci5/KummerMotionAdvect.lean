import Ricci5.KummerMotionMixed

/-! # Differentiating a scalar along the negative connection trace -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

theorem eval_expand (L : Z →L[ℝ] ℝ) (v : Space5) :
    L (1,-v) = L tau - ∑ i, v i * L (ax i) := by
  have e : (1,-v) = tau - ∑ i, v i • ax i := by
    ext
    · simp [tau,ax,Prod.fst_sum]
    · simp [tau,ax,coord,Prod.snd_sum,Pi.single_apply,Finset.sum_apply]
  rw [e,map_sub,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem advect (d : DifferentiableAt ℝ f (move F z)) (e : Follows F g z) :
    HasDerivAt (fun s => f (move F (s,z.2)))
      (clock f (move F z) - drift (g z.1) (sl f z.1) (F z)) z.1 := by
  have q : HasDerivAt (fun s => F (s,z.2)) (-(W (g z.1) (F z))) z.1 :=
    hasDerivAt_pi.mpr e
  have k := d.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id' _).prodMk q)
  apply k.congr_deriv
  rw [eval_expand,clock_eq d]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (dx_eq d i).symm

def entry (g : Family) (i j : Index5) (z : Z) := g z.1 z.2 i j

def twist (g : Family) (z : Z) := jac (W (g z.1)) z.2

def matrixR (g : Family) (z : Z) :=
  (-2 : ℝ) • ricciMatrix (g z.1) z.2 + ((twist g z)ᵀ * g z.1 z.2 + g z.1 z.2 * twist g z)

structure Gauged (g : Family) (z : Z) : Prop where
  positive : (g z.1 z.2).PosDef
  smooth : ∀ i j, ContDiffAt ℝ ∞ (entry g i j) z
  equation : ∀ i j, clock (entry g i j) z - lieMetric (g z.1) (W (g z.1)) z.2 i j =
    -2 * ricci (g z.1) z.2 i j

theorem Gauged.rate (d : Gauged g z) (i j : Index5) :
    clock (entry g i j) z - drift (g z.1) (sl (entry g i j) z.1) z.2 = matrixR g z i j := by
  have h := d.equation i j
  simp only [lieMetric,Finset.sum_add_distrib] at h
  rw [matrixR,Matrix.add_apply,Matrix.smul_apply]
  simp only [twist,ricciMatrix,Matrix.add_apply,Matrix.mul_apply,
    transpose_apply,smul_eq_mul,jac,drift,
    fun l => mul_comm (g z.1 z.2 i l) (∂₀ (fun y => W (g z.1) y l) j z.2)]
  change clock (entry g i j) z - (∑ k, W (g z.1) z.2 k * ∂₀ (fun y => g z.1 y i j) k z.2) = _
  linarith only [h]

theorem material (a : Gauged g (move F z)) (e : Follows F g z) (i j : Index5) :
    HasDerivAt (fun s => g s (F (s,z.2)) i j) (matrixR g (move F z) i j) z.1 := by
  rw [←a.rate]
  exact advect ((a.smooth i j).differentiableAt (by simp)) e

end Ricci5.Motion
