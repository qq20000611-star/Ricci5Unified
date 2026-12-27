import Ricci5.KummerSchauderApproximation
import Ricci5.KummerRoughDifferences
import Ricci5.FibreDualSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Subtract two C² solutions of the same inhomogeneous equation in
one fixed system of scale charts. Bochner's formula gives a scalar
subsolution on each entire open ball. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Concentration Concentration.Physical Concentration.Physical.CutMetric

namespace Concentration.Physical.CutMetric.SchauderPatch

theorem read_sub (A : SchauderPatch) (P : BackgroundScale) (ν : ℝ) (u v : OneForm) :
    A.read P ν (u-v) = A.read P ν u - A.read P ν v := by
  cases A with
  | flat x => exact cover_sub u v
  | cone b i r z =>
    funext x j
    simp only [read,lifted_sub,Dilation.form,Pi.sub_apply,mul_sub]
  | cap b i z =>
    funext x
    simp only [read,realCap,asReal,capNormal,CapHodgeScale.pull,representative_sub,
      map_sub,smul_sub,coeff_sub,Pi.sub_apply]

end Concentration.Physical.CutMetric.SchauderPatch

namespace RealGeometry
variable {P : BackgroundScale} {patch : Resolved → SchauderPatch} {ν α δ M N : ℝ}
    {u v f : OneForm}

/-- A classical solution in the selected scale charts. No a priori
size or Hölder bound on the solution or the source is assumed. -/
structure ChartSolution (P : BackgroundScale) (patch : Resolved → SchauderPatch)
    (ν δ : ℝ) (u f : OneForm) : Prop where
  valid : ∀ y, (patch y).valid P y δ
  regular : ∀ y, ∀ {x}, x ∈ ball (patch y).center δ →
    ContDiffAt ℝ 2 ((patch y).read P ν u) x
  equation : ∀ y, ∀ x ∈ ball (patch y).center δ,
    roughOne ((patch y).metric P) ((patch y).read P ν u) x = (patch y).read P (ν+2) f x

theorem BallSolution.regular (hu : BallSolution P patch ν α δ M N u f) (y : Resolved)
    {x : R} (hx : x ∈ ball (patch y).center δ) :
    ContDiffAt ℝ 2 ((patch y).read P ν u) x := by
  have h := hu.bound y _ (mem_ball.mp hx)
  exact h.reg x (mem_closedBall.mpr le_rfl)

theorem BallSolution.classical (h : BallSolution P patch ν α δ M N u f) :
    ChartSolution P patch ν δ u f := ⟨h.valid,fun y => h.regular y,h.equation⟩

theorem ChartSolution.bochner (hu : ChartSolution P patch ν δ u f)
    (hv : ChartSolution P patch ν δ v f) (y : Resolved)
    {x : R} (hx : x ∈ ball (patch y).center δ) :
    let A := patch y
    let w := A.read P ν (u-v)
    let g := A.metric P
    ContDiffAt ℝ 2 w x ∧ roughOne g w x = 0 ∧
      ContDiffAt ℝ 2 (Bochner.pair g w w) x ∧
      0 ≤ Bochner.scalarLap g (Bochner.pair g w w) x := by
  let A := patch y
  have reg := (hu.valid y).regular (ball_subset_closedBall hx)
  have a := hu.regular y hx
  have b := hv.regular y hx
  have c : ContDiffAt ℝ 2 (A.read P ν (u-v)) x := by
    rw [SchauderPatch.read_sub]
    exact a.sub b
  have eq : roughOne (A.metric P) (A.read P ν (u-v)) x = 0 := by
    rw [SchauderPatch.read_sub,
      rough_one_difference reg (contDiffAt_pi.mp a) (contDiffAt_pi.mp b),
      hu.equation y x hx,hv.equation y x hx,sub_self]
  exact ⟨c,eq,Bochner.sq_smooth reg (contDiffAt_pi.mp c),
    Bochner.subharmonic reg (contDiffAt_pi.mp c) (fun j => congrFun eq j)⟩

end RealGeometry
end Ricci5.Kummer
