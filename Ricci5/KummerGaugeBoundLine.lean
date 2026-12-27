import Ricci5.KummerScalarFlowHeat
import Ricci5.KummerConeMaximum

/-! # Maximum principle for a positive metric in physical coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.GaugeBound

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g : MetricField} {f h : Space5 → ℝ} {x : Space5} {i j k l a b : Index5}

open Motion
open ScalarFlow
variable {u v : Family} {z y : Z} {t : ℝ}

def path (x v : Space5) (t : ℝ) := x + t • v

theorem velocity (x v : Space5) (t : ℝ) : HasDerivAt (path x v) v t := by
  simpa only [path,one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x

theorem expand (v : Space5) : v = ∑ i, v i • (Pi.single i 1 : Space5) := by
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem derivative {v : Space5} (h : DifferentiableAt ℝ f (path x v t)) :
    HasDerivAt (f ∘ path x v) (∑ i, v i * ∂₀ f i (path x v t)) t := by
  apply (h.hasFDerivAt.comp_hasDerivAt t (velocity x v t)).congr_deriv
  conv_lhs => arg 2; rw [expand v]
  simp only [map_sum,map_smul,smul_eq_mul,partialDeriv]

theorem line (d : ContDiffAt ℝ 2 f x) (k : IsLocalMax f x) (v : Space5) :
    ∑ i, ∑ j, v i * v j * ∂₀ (∂₀ f j) i x ≤ 0 := by
  have e : path x v 0 = x := by simp [path]
  have r : ContinuousAt (path x v) 0 := (velocity x v 0).continuousAt
  have u : IsLocalMax f (path x v 0) := by rwa [e]
  have l : ContDiffAt ℝ 2 f (path x v 0) := by rwa [e]
  have c := Kummer.FlatCone.line_second_nonpos (u.comp_continuous r)
    (l.continuousAt.comp r)
  have b : deriv (f ∘ path x v) =ᶠ[𝓝 0] fun t => ∑ j, v j * ∂₀ f j (path x v t) :=
    (r.eventually (l.eventually (by norm_num))).mono fun _ a =>
      (derivative (a.differentiableAt (by norm_num))).deriv
  have a := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
    (derivative (x:=x) (t:=0) (v:=v) (jet_diff l j)).const_mul (v j)
  simp only [Function.comp_apply] at a
  rw [b.deriv_eq,a.deriv,e] at c
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,← mul_assoc,mul_comm (v _) (v _)] at c ⊢
  exact c

open scoped MatrixOrder in
theorem nonpos (d : ContDiffAt ℝ 2 f x) (k : IsLocalMax f x) (p : (g x).PosDef) :
    HeatGauge.lap g f x ≤ 0 := by
  obtain ⟨B,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp p.inv.posSemidef.nonneg
  simp only [HeatGauge.lap,e,Matrix.mul_apply,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonpos fun i _ => line d k (B i)

end Ricci5.GaugeBound
