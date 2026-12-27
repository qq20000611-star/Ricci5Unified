import Ricci5.EguchiHansonBilinearCutoff
import Ricci5.EguchiHansonNormalTensor

/-! The Green formula on the complete Eguchi--Hanson space for
different normal fields. No boundary term is discarded by hypothesis. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open Ricci5.EguchiHanson.Link
variable {a : ℝ} {P H : Field}

def LeftOn (a : ℝ) (H : Field) : Prop :=
  ∀ y∈regularBox a, ∀ᶠ p in 𝓝 (coords y), LeftForm (H p)

theorem mixed_cut_zero (ha : 0<a) (p : NormalTensor a P) (h : NormalTensor a H)
    (sp : LeftOn a P) (sh : LeftOn a H) (n : ℕ) :
    (∫ y, cutoffPair (fun u => operatorPair a P H u+4*derivativePair a P H u)
      (fun u => 4*boundaryPair a P H u) n y ∂metricEndVolume a a)=0 := by
  have d (n) (y) (m : y∈regularBox a) : VD (mixedCut a P H n) (coords y) :=
    mixed_diff ha m (FD_of_C2 (p.tensor.c2 m)) (h.tensor.c2 m) n
  have r : NormalFlux a (mixed a P H) := p.mixedFlux h
  have e := mixed_value a P H
  have i := cut_grad_mem ha e d r.represents r.diff n
  have z := integral_divergence ha (d n) (r.box_of_cut e ha n) i
  have q : (fun y => cutoffPair (fun u => operatorPair a P H u+4*derivativePair a P H u)
      (fun u => 4*boundaryPair a P H u) n y)=ᵐ[metricEndVolume a a]
      fun y => 4*divergence a (mixedCut a P H n) (coords y) := by
    filter_upwards [ae_box ha] with y m
    exact mixed_identity ha m (FD_of_C2 (p.tensor.c2 m)) (sp y m).self_of_nhds
      (h.tensor.c2 m) (sh y m) n
  rw [integral_congr_ae q,integral_const_mul,z,mul_zero]

theorem complete_green (ha : 0<a) (p : NormalTensor a P) (h : NormalTensor a H)
    (sp : LeftOn a P) (sh : LeftOn a H)
    (i : Integrable (operatorPair a P H) (metricEndVolume a a))
    (j : Integrable (derivativePair a P H) (metricEndVolume a a))
    (k : Integrable (boundaryPair a P H) (metricEndVolume a a)) :
    (∫ y, operatorPair a P H y ∂metricEndVolume a a)=
      -4*(∫ y, derivativePair a P H y ∂metricEndVolume a a) := by
  have e := remove_cutoff (F:=fun u => operatorPair a P H u+4*derivativePair a P H u)
    (G:=fun u => 4*boundaryPair a P H u)
    (i.add (j.const_mul 4)) (k.const_mul 4) (mixed_cut_zero ha p h sp sh)
  rw [integral_add i (j.const_mul 4),integral_const_mul] at e
  linarith only [e]

end Ricci5.EguchiHanson.AngularForms.FrameJet
