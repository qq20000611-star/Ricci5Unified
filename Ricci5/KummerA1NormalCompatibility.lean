import Ricci5.KummerA1Generator

/-! # Metric compatibility of the four-dimensional transport system -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


def Compatible (D : Set Y) (H M : MF N) :=
  ∀ z ∈ D, (mat M z)ᵀ * mat H z + mat (MX 0 H) z + mat H z * mat M z = 0

theorem Invariant.normal_x (g : Invariant (cyl S T R) a k G)
    (v : Arc S T R L (density G) Z) (i j : N) (e : z ∈ cyl S T L) :
    X 0 (normalMetric G Z i j) z = X 0 Z z *
      ((∑ r : N, gamma G r.succ 0 i.succ (lift (axMap Z) z) *
        normalMetric G Z r j z) +
      (∑ r : N, normalMetric G Z i r z * gamma G r.succ 0 j.succ (lift (axMap Z) z))) := by
  have h := g.toMetricData.compatible_ij 0 i.succ j.succ (v.maps e)
  have f (r : N) := g.zt r.succ_ne_zero (v.maps e)
  simp only [fixed_point] at f
  rw [Fin.sum_univ_succ (n:=4),Fin.sum_univ_succ (n:=4),f i,f j,zero_mul,mul_zero,zero_add,zero_add] at h
  rw [normalMetric,normalBlock,pin_x v (g.reg.smooth _ _) e]
  exact congrArg (X 0 Z z * ·) h

theorem Invariant.normal_compatible (g : Invariant (cyl S T R) a k G)
    (v : Arc S T R L (density G) Z) : Compatible (cyl S T L) (normalMetric G Z) (generator G Z) := by
  intro z e
  apply Matrix.ext
  intro i j
  change (∑ r, generator G Z r i z * normalMetric G Z r j z) +
    X 0 (normalMetric G Z i j) z +
    (∑ r, normalMetric G Z i r z * generator G Z r j z) = 0
  rw [g.normal_x v i j e,mul_add,Finset.mul_sum,Finset.mul_sum]
  have h₁ : ∀ r : N, generator G Z r i z * normalMetric G Z r j z =
      -(X 0 Z z * (gamma G r.succ 0 i.succ (lift (axMap Z) z) * normalMetric G Z r j z)) :=
    fun r => by rw [generator_eq]; ring
  have h₂ : ∀ r : N, normalMetric G Z i r z * generator G Z r j z =
      -(X 0 Z z * (normalMetric G Z i r z * gamma G r.succ 0 j.succ (lift (axMap Z) z))) :=
    fun r => by rw [generator_eq]; ring
  simp only [h₁,h₂,Finset.sum_neg_distrib]; abel

end Ricci5.Kummer.AxisChart
