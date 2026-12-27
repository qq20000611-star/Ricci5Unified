import Ricci5.KummerMotionAdvect

/-! # The metric and Ricci rates under a time-dependent local diffeomorphism -/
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

def pull (F : Map) (g : Family) : Family :=
  fun t x => (J F (t,x))ᵀ * g t (F (t,x)) * J F (t,x)

def Vel (K : ℝ → MetricMatrix) (L : MetricMatrix) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun u => K u i j) (L i j) t

variable {K R : ℝ → MetricMatrix} {U V : MetricMatrix}

theorem Vel.trans (h : Vel K U t) : Vel (fun u => (K u)ᵀ) Uᵀ t :=
  fun i j => h j i

theorem Vel.mul (h : Vel K U t) (l : Vel R V t) :
    Vel (fun u => K u * R u) (U * R t + K t * V) t := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (h i k).fun_mul (l k j)

theorem cancel (J L G R : MetricMatrix) :
    ((-(L * J))ᵀ * G + Jᵀ * ((-2:ℝ) • R + (Lᵀ * G + G * L))) * J +
        Jᵀ * G * (-(L * J)) = (-2:ℝ) • (Jᵀ * R * J) := by
  simp only [transpose_neg,transpose_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  abel

theorem pull_velocity (a : Gauged g (move F z)) (d : ContDiffAt ℝ ∞ F z)
    (e : ∀ᶠ y in 𝓝 z, Follows F g y)
    (h : MetricChangeAt (pull F g z.1) (g z.1) (sl F z.1) z.2) :
    Vel (fun s => pull F g s z.2) ((-2:ℝ) • ricciMatrix (pull F g z.1) z.2) z.1 := by
  have k : Vel (fun s => J F (s,z.2)) (-(twist g (move F z) * J F z)) z.1 :=
    jac_speed h.target d e
  have r : Vel (fun s => g s (F (s,z.2))) (matrixR g (move F z)) z.1 :=
    material a e.self_of_nhds
  rw [h.ricci,←cancel (L:=twist g (move F z)) (G:=g z.1 (F z))]
  exact (k.trans.mul r).mul k

theorem pull_smooth (d : ContDiffAt ℝ ∞ F z)
    (r : ∀ i j, ContDiffAt ℝ ∞ (entry g i j) (move F z)) (i j : Index5) :
    ContDiffAt ℝ ∞ (entry (pull F g) i j) z := by
  unfold entry pull
  simp only [Matrix.mul_apply,transpose_apply]
  refine ContDiffAt.sum fun l _ => ContDiffAt.mul (ContDiffAt.sum fun k _ => ?_) (J_smooth d l j)
  exact (J_smooth d k i).mul ((r k l).comp z (move_smooth d))

end Ricci5.Motion
