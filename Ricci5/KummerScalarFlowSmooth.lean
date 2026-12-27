import Ricci5.KummerScalarFlowStrong
import Ricci5.KummerMotionStraight

/-! # Regularity of curvature as a spacetime function -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.ScalarFlow

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g f h : MetricField} {x : Space5} {i j k l a b : Index5}

open Motion
open LocalMetric.ShiftedSlice.Bochner
variable {u v : Family} {z y : Z} {t : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem inv_smooth {A : X → MetricMatrix} {z : X}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z) (det : (A z).det ≠ 0) (i j : Index5) :
    ContDiffAt ℝ ∞ (fun w => (A w)⁻¹ i j) z := by
  have smooth_det {B : X → MetricMatrix}
      (hb : ∀ k l, ContDiffAt ℝ ∞ (fun w => B w k l) z) :
      ContDiffAt ℝ ∞ (fun w => (B w).det) z := by
    simp_rw [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    exact contDiffAt_prod fun k _ => hb (σ k) k
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply ((smooth_det h).inv det).mul
  apply smooth_det
  intro k l
  by_cases eq : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne eq]
    exact h k l

def gamma (u : Family) (l i j : Index5) (z : Z) := Γ (u z.1) z.2 l i j
def cometric (u : Family) (i j : Index5) (z : Z) := (u z.1 z.2)⁻¹ i j
def curvature (u : Family) (z : Z) := scalar (u z.1) z.2

structure Smooth (u : Family) (z : Z) : Prop where
  positive : (u z.1 z.2).PosDef
  smooth : ∀ i j, ContDiffAt ℝ ∞ (entry u i j) z

namespace Smooth
variable (r : Smooth u z)
include r

theorem inv (i j : Index5) : ContDiffAt ℝ ∞ (cometric u i j) z :=
  inv_smooth (A:=fun y : Z => u y.1 y.2) r.smooth r.positive.det_pos.ne' i j

theorem symbol (l i j : Index5) : ContDiffAt ℝ ∞ (gamma u l i j) z := by
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro k _
  exact (r.inv l k).mul (((dx_smooth (r.smooth j k) i).add
    (dx_smooth (r.smooth i k) j)).sub (dx_smooth (r.smooth i j) k))

theorem ric (k j : Index5) :
    ContDiffAt ℝ ∞ (fun y : Z => ricci (u y.1) y.2 k j) z := by
  apply ContDiffAt.sum
  intro i _
  refine ((dx_smooth (r.symbol i j k) i).sub (dx_smooth (r.symbol i i k) j)).add ?_
  apply ContDiffAt.sum
  intro m _
  exact ((r.symbol m j k).mul (r.symbol i i m)).sub
    ((r.symbol m i k).mul (r.symbol i j m))

theorem scalar : ContDiffAt ℝ ∞ (curvature u) z :=
  ContDiffAt.sum (s:=Finset.univ) fun i _ => ContDiffAt.sum (s:=Finset.univ) fun j _ =>
    (r.inv i j).mul (r.ric i j)

end Smooth

theorem strong (r : ∀ᶠ y in 𝓝 z, Smooth u y) : Strong (u z.1) z.2 := by
  have d : ContDiffAt ℝ ∞ (fun x => (z.1,x)) z.2 := by fun_prop
  have m := r.self_of_nhds
  exact ⟨⟨(d.continuousAt.eventually r).mono fun _ h => h.positive,
    fun i j => ((m.smooth i j).comp z.2 d).of_le (by simp)⟩,
    fun l i j => ((m.symbol l i j).comp z.2 d).of_le (by simp)⟩

end Ricci5.ScalarFlow
