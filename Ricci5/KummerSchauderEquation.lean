import Ricci5.KummerSchauderCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Each patch of the uniform cover carries the rescaled rough
equation on the entire closed ball, including its boundary. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric

namespace SchauderPatch

def metric (P : BackgroundScale) : SchauderPatch → SecondOrder.MetricField
  | .cap .. => CapBlowup.rescale P (CapBlowup.background P)
  | .cone _ _ r _ => Dilation.metric 0 r (annulus P)
  | .flat _ => FlatCone.flatMetric 1

theorem valid.equation {A : SchauderPatch} {P : BackgroundScale} {δ : ℝ} {y : Resolved}
    (h : A.valid P y δ) {u f : OneForm} (eq : Equation P u f) (ν : ℝ)
    {x : R} (hx : x ∈ closedBall A.center δ) :
    roughOne (A.metric P) (A.read P ν u) x = A.read P (ν+2) f x := by
  have inside := h.2.2 hx
  cases A with
  | cap b i z =>
    let q : affineDomain := ⟨CapHodgeScale.linear P.a (coord.symm x),inside.1⟩
    have atX : coord q.val = DiagonalChart.point (CapBlowup.stretch P.a) x := by
      change coord (CapHodgeScale.linear P.a (coord.symm x)) = _
      rw [CapBlowup.coord_dilate,ContinuousLinearEquiv.apply_symm_apply]
    have e := eq.cap b i q
    rw [atX] at e
    rw [metric,read,read,CapBlowup.normalized,CapBlowup.normalized,CapBlowup.rescale,
      DiagonalChart.rough (CapBlowup.stretch_ne P.ha) P.ha]
    have a : P.a^(ν-1)*P.a^2=P.a^(ν+2-1) := by
      rw [show ν+2-1=ν-1+(2:ℝ) by ring,Real.rpow_add P.ha,Real.rpow_two]
    funext j
    unfold DiagonalChart.form
    rw [a,e]
  | cone b i r z =>
    have pos : 0 < r := h.1.1.1
    have ne : x ≠ 0 := by
      have hn : lead i (coord.symm x) ≠ 0 := inside.1
      rintro rfl
      cases i <;> simp [lead] at hn
    have e := eq.cone b _ (smul_ne_zero pos.ne' ne) inside.2
    funext j
    rw [metric,read,Dilation.rough,read]
    simp only [Dilation.form,Dilation.coord,zero_add,e,Real.rpow_add pos,Real.rpow_two]
  | flat a =>
    have reg : quotientPoint (wrap x) ∈ regular := inside.1
    apply eq.outer x reg
    intro b hit
    have lt := inside.2 b
    rw [← center_eq (wrap x) reg] at lt
    exact lt.not_ge hit.2

end SchauderPatch
end CutMetric
end Physical
end Ricci5.Kummer.Concentration
