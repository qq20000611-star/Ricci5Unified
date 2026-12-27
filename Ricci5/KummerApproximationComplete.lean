import Ricci5.KummerApproximationNorm
import Ricci5.KummerApproximationSeries
import Mathlib.Analysis.Normed.Group.Completeness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Completeness of the source space defined by bounded approximation.
Point evaluations identify the remainder of each series with its tail,
so the approximating bounds control convergence in the source norm. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry.ApproxSource
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

/-- The bound on the tail is measured in the norm of the source space,
although the smooth approximations only converge pointwise. -/
theorem sum_with_remainder {f : ℕ → ApproxSource P lo ha hb} {A : ℕ → ℝ}
    (h : ∀ i, BoundedApproximation P lo ha hb (A i) (toForm (f i))) (s : Summable A) :
    ∃ v : ApproxSource P lo ha hb, ‖v‖ ≤ ∑' n, A n ∧
      (∀ k, ‖(∑ i ∈ Finset.range k, f i) - v‖ ≤ ∑' n, A (n+k)) ∧
      Tendsto (fun k => ∑ i ∈ Finset.range k, f i) atTop (𝓝 v) := by
  obtain ⟨w,b,lim⟩ := BoundedApproximation.series h s
  let v := ofBound b
  have bound (k : ℕ) : ‖(∑ i ∈ Finset.range k, f i) - v‖ ≤ ∑' n, A (n+k) := by
    obtain ⟨u,d,tail⟩ := BoundedApproximation.series (fun n => h (n+k))
      ((summable_nat_add_iff k).mpr s)
    have eq : v - (∑ i ∈ Finset.range k, f i) = ofBound d := by
      apply toForm_injective P lo ha hb
      rw [map_sub,map_sum,toForm_ofBound b,toForm_ofBound d]
      funext y
      apply ContinuousLinearMap.ext
      intro z
      simp only [Pi.sub_apply,sub_apply,Finset.sum_apply,sum_apply]
      exact ((hasSum_nat_add_iff' k).mpr (lim y z)).unique (tail y z)
    rw [norm_sub_rev,eq]
    exact ofBound_norm_le d
  exact ⟨v,ofBound_norm_le b,bound,tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) bound (tendsto_sum_nat_add A))⟩

instance : CompleteSpace (ApproxSource P lo ha hb) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro f hf
  let A (i : ℕ) := ‖f i‖ + (1/2:ℝ)^i
  have s : Summable A := hf.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have gt (i : ℕ) : ‖f i‖ < A i := lt_add_of_pos_right _ (by positivity)
  obtain ⟨v,_,_,lim⟩ := sum_with_remainder (fun i => approx (f i) (gt i)) s
  exact ⟨v,lim⟩

theorem eval_norm_le (f : ApproxSource P lo ha hb) (y : Resolved) (w : SurfaceTangent y) :
    ‖toForm f y w‖ ≤ Real.sqrt ((fourth P.a y)^((-(ν+2))/2) * P.energy y w) * ‖f‖ := by
  rw [mul_comm]
  exact (weight_test_iff P (ν+2) _ (norm_nonneg f)).mp f.weight y w

/-- Evaluation at a tangent vector is continuous in the source norm. -/
def evalCLM (y : Resolved) (w : SurfaceTangent y) : ApproxSource P lo ha hb →L[ℝ] ℂ :=
  let e : ApproxSource P lo ha hb →ₗ[ℝ] ℂ := {
    toFun f := toForm f y w
    map_add' a b := by rw [map_add]; rfl
    map_smul' t a := by rw [map_smul]; rfl }
  e.mkContinuous (Real.sqrt ((fourth P.a y)^((-(ν+2))/2) * P.energy y w))
    (fun f => eval_norm_le f y w)

@[simp] theorem evalCLM_apply (f : ApproxSource P lo ha hb) (y : Resolved) (w : SurfaceTangent y) :
    evalCLM y w f = toForm f y w := rfl

theorem evalCLM_bound (P : BackgroundScale) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (y : Resolved) (w : SurfaceTangent y) :
    ‖(evalCLM y w : ApproxSource P lo ha hb →L[ℝ] ℂ)‖ ≤
      Real.sqrt ((fourth P.a y)^((-(ν+2))/2) * P.energy y w) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun f => eval_norm_le f y w)

end Ricci5.Kummer.RealGeometry.ApproxSource
