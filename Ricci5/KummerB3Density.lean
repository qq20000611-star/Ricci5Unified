import Ricci5.KummerB3Evaluation

/-! # The metric density and its derivatives on the fixed space of two-forms -/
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

def FormSpace.Acts (F : FormSpace μ H) (L : End H) (U : X → Mat) :=
  ∀ h, F.val (L h) =ᵐ[μ] fun x => action (U x) (F.val h x)

def change (b : Mat) (r : ℝ) (A : Mat) := r • (b*A*b)

theorem density_rule {b U : Mat} (bs : bᵀ = b) (us : Uᵀ = U) (r : ℝ) (A : Mat) :
    r • (dualD b U * A * b + b*A*dualD b U) + ((b*U).trace*r/2) • (b*A*b) =
    ((b*U).trace/2) • change b r A - change b r (action (U*b) A) := by
  simp only [change,action,dualD,transpose_mul,bs,us,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc,Matrix.neg_mul,Matrix.mul_neg,smul_add,smul_neg,smul_smul]
  rw [show (b*U).trace*r/2 = (b*U).trace/2*r by ring]
  abel

/-- A metric germ in the marking at 0. G is the density on L²,
C is the two-slot action of the velocity with one raised index.
Smooth operator paths on the compact fibre are given without their rates. -/
structure MetricPath (F : FormSpace μ H) where
  g : ℝ → X → Mat
  b : ℝ → X → Mat
  r : ℝ → X → ℝ
  U : ℝ → X → Mat
  W : X → Mat
  G : ℝ → End H
  C : ℝ → End H
  unit : ∀ x, b 0 x = 1
  base : ∀ x, r 0 x = 1
  inv : ∀ᶠ s in 𝓝 0, ∀ x, b s x * g s x = 1
  sym : ∀ᶠ s in 𝓝 0, ∀ x, (b s x)ᵀ = b s x ∧ (U s x)ᵀ = U s x
  metric : ∀ᶠ s in 𝓝 0, ∀ x, HasDerivAt (fun t => g t x) (U s x) s
  smooth : ∀ᶠ s in 𝓝 0, ∀ x, DifferentiableAt ℝ (fun t => b t x) s
  volume : ∀ᶠ s in 𝓝 0, ∀ x, HasDerivAt (fun t => r t x) ((b s x * U s x).trace*r s x/2) s
  accel : ∀ x, HasDerivAt (fun s => U s x) (W x) 0
  density : ∀ᶠ s in 𝓝 0, ∀ h, F.val (G s h) =ᵐ[μ] fun x => change (b s x) (r s x) (F.val h x)
  slots : ∀ᶠ s in 𝓝 0, F.Acts (C s) (fun x => U s x*b s x)
  dG : ∀ᶠ s in 𝓝 0, DifferentiableAt ℝ G s
  dC : DifferentiableAt ℝ C 0

namespace MetricPath
variable {F : FormSpace μ H} (p : MetricPath F)

theorem center : p.G 0 = 1 := by
  ext h
  apply F.ext_ae
  simpa only [change,p.unit,p.base,one_apply_eq_self,Matrix.mul_one,Matrix.one_mul,one_smul] using
    p.density.self_of_nhds h

theorem acts : F.Acts (p.C 0) (p.U 0) := by
  simpa only [p.unit,Matrix.mul_one] using p.slots.self_of_nhds

theorem dual :
    ∀ᶠ s in 𝓝 0, ∀ x, HasDerivAt (fun t => p.b t x) (dualD (p.b s x) (p.U s x)) s := by
  filter_upwards [eventually_eventually_nhds.mpr p.inv,p.metric,p.smooth] with s e g b
  exact fun x => dual_derivative (g := fun t => p.g t x) (e.mono fun _ h => h x) (g x) (b x)

theorem rate :
    ∀ᶠ s in 𝓝 0, ∀ h, F.val (deriv p.G s h) =ᵐ[μ] fun x =>
      ((p.b s x*p.U s x).trace/2) • change (p.b s x) (p.r s x) (F.val h x) -
        change (p.b s x) (p.r s x) (action (p.U s x*p.b s x) (F.val h x)) := by
  filter_upwards [p.dG,p.dual,p.sym,p.volume,eventually_eventually_nhds.mpr p.density]
    with s d b a r e
  intro h
  have k : HasDerivAt (fun t => p.G t h) (deriv p.G s h) s := by
    simpa using d.hasDerivAt.clm_apply (hasDerivAt_const s h)
  apply F.derivative (f := fun t x => change (p.b t x) (p.r t x) (F.val h x))
    k (e.mono fun _ q => q h)
  intro x i j
  apply entry_derivative
  exact ((r x).fun_smul (((b x).mul_const (F.val h x)).fun_mul (b x))).congr_deriv
    (density_rule (a x).1 (a x).2 _ _)

theorem first (h : H) : F.val (deriv p.G 0 h) =ᵐ[μ] fun x =>
    ((p.U 0 x).trace/2) • F.val h x - action (p.U 0 x) (F.val h x) := by
  simpa only [p.unit,p.base,change,Matrix.one_mul,Matrix.mul_one,one_smul] using
    p.rate.self_of_nhds h

def Traceless := ∀ᶠ s in 𝓝 0, ∀ x, (p.b s x*p.U s x).trace = 0

theorem transport (tf : p.Traceless) :
    ∀ᶠ s in 𝓝 0, HasDerivAt p.G (-(p.G s*p.C s)) s := by
  filter_upwards [p.rate,p.dG,tf,p.density,p.slots] with s a d t g c
  apply d.hasDerivAt.congr_deriv
  ext h
  apply F.ext_ae
  change F.val _ =ᵐ[μ] F.val (-(p.G s (p.C s h)))
  rw [← neg_one_smul ℝ (p.G s (p.C s h))]
  filter_upwards [a h,F.smul (-1) (p.G s (p.C s h)),g (p.C s h),c h] with x ha hs hg hc
  rw [ha,hs,hg,hc,t,zero_div,zero_smul,zero_sub,neg_one_smul]

def second (x) := p.W x - p.U 0 x * p.U 0 x

theorem differentiated : F.Acts (deriv p.C 0) p.second := by
  intro h
  have k : HasDerivAt (fun t => p.C t h) (deriv p.C 0 h) 0 := by
    simpa using p.dC.hasDerivAt.clm_apply (hasDerivAt_const 0 h)
  apply F.derivative (f := fun t x => action (p.U t x * p.b t x) (F.val h x))
    k (p.slots.mono fun _ q => q h)
  intro x i j
  apply entry_derivative
  have b := p.dual.self_of_nhds x
  have d : HasDerivAt (fun t => p.U t x * p.b t x) (p.second x) 0 :=
    ((p.accel x).fun_mul b).congr_deriv (by
      simp only [second,p.unit,dualD,Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,sub_eq_add_neg])
  have tr : HasDerivAt (fun t => (p.U t x*p.b t x)ᵀ) (p.second x)ᵀ 0 :=
    (Matrix.transposeLinearEquiv I I ℝ ℝ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d
  exact (d.mul_const (F.val h x)).add (tr.const_mul (F.val h x))

end MetricPath
end Ricci5.Kummer.Projection.Tensor
