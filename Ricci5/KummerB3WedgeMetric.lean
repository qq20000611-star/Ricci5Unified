import Ricci5.KummerB3WedgeAction
import Mathlib.Analysis.Calculus.MeanValue

/-! # Invariance of the wedge form along a metric path -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


theorem change_skew {b A : Mat} (h : bᵀ = b) (a : Aᵀ = -A) (r) :
    (change b r A)ᵀ = -(change b r A) := by
  simp only [change,transpose_smul,transpose_mul,h,a,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.mul_assoc,smul_neg]

theorem change_adjoint {b : Mat} (h : bᵀ = b) (r : ℝ) (A B : Mat) :
    pair (change b r A) B = pair A (change b r B) := by
  simp only [pair,change,as_trace,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,transpose_mul,h,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm b]
  simp only [Matrix.mul_assoc]

theorem change_action {b U : Mat} (h : bᵀ = b) (a : Uᵀ=U) (r : ℝ) (A : Mat) :
    ((b*U).trace/2) • change b r A - change b r (action (U*b) A) =
      densityRate (b*U) (change b r A) := by
  simp only [densityRate,change,action,transpose_mul,h,a,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_assoc,smul_add,Matrix.smul_mul,Matrix.mul_smul]

namespace MetricPath
variable {F : FormSpace μ H} (p : MetricPath F)

theorem changes :
    ∀ᶠ s in 𝓝 0, ∀ x A, HasDerivAt (fun t => change (p.b t x) (p.r t x) A)
      (densityRate (p.b s x*p.U s x) (change (p.b s x) (p.r s x) A)) s := by
  filter_upwards [p.dual,p.sym,p.volume] with s b h r
  intro x A
  exact ((r x).fun_smul (((b x).mul_const A).fun_mul (b x))).congr_deriv
    ((density_rule (h x).1 (h x).2 _ _).trans (change_action (h x).1 (h x).2 _ _))

theorem invariant :
    ∀ᶠ t in 𝓝 0, ∀ x A B, Aᵀ = -A → Bᵀ = -B →
      wedge (change (p.b t x) (p.r t x) A) (change (p.b t x) (p.r t x) B) =
        wedge A B := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (p.changes.and p.sym)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  intro x A B a b
  let g := fun s => wedge (change (p.b s x) (p.r s x) A) (change (p.b s x) (p.r s x) B)
  have d : ∀ s ∈ Metric.ball 0 r, HasDerivAt g 0 s := by
    intro s hs
    obtain ⟨v,sy⟩ := h hs
    exact (wedge_d (v x A) (v x B)).congr_deriv
      (rate_wedge (change_skew (sy x).1 a _) (change_skew (sy x).1 b _) _)
  have e : g t = g 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun s hs => (d s hs).differentiableAt.differentiableWithinAt) (fun s hs => (d s hs).deriv)
      ht (Metric.mem_ball_self hr)
  refine e.trans ?_
  simp only [g,p.unit,p.base,change,Matrix.one_mul,Matrix.mul_one,one_smul]

end MetricPath

end Ricci5.Kummer.Projection.Tensor

