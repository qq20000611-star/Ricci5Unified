import Ricci5.EguchiHansonSquarePair

/-! The cutoff energy identity is an equality of bona fide integrals,
also when the uncut first derivative is not yet known to be in L². -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open Ricci5.EguchiHanson.Link
variable {a : ℝ} {P H : Field}

open Ricci5.Kummer.Radial

def selfCut (a : ℝ) (P : Field) := cutoffPair
  (fun u => operatorPair a P P u+4*derivativePair a P P u)
  (fun u => 4*boundaryPair a P P u)

theorem selfCut_mem (ha : 0<a) (p : NormalTensor a P) (sp : LeftOn a P) (n : ℕ) :
    Integrable (selfCut a P n) (metricEndVolume a a) := by
  have d (n) (y) (m : y∈regularBox a) : VD (mixedCut a P P n) (coords y) :=
    mixed_diff ha m (FD_of_C2 (p.tensor.c2 m)) (p.tensor.c2 m) n
  have r : NormalFlux a (mixed a P P) := p.mixedFlux p
  have i := cut_grad_mem ha (mixed_value a P P) d r.represents r.diff n
  have dm : Measurable (fun y => ENNReal.ofReal (boxDensity y)) := by unfold boxDensity; fun_prop
  rw [box_eq ha]
  apply (integrable_withDensity_iff_integrable_smul' dm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).2
  have si : IntegrableOn (fun y => ∑ k,boxGrad a (mixedCut a P P n) k y) (regularBox a) :=
    integrable_finset_sum _ (fun k _ => i k)
  refine (si.integrable.const_mul 4).congr ?_
  filter_upwards [ae_restrict_mem (open_box a).measurableSet] with y m
  simp only [ENNReal.toReal_ofReal (box_density_pos ha m).le,smul_eq_mul]
  have e : selfCut a P n y=4*divergence a (mixedCut a P P n) (coords y) :=
    mixed_identity ha m (FD_of_C2 (p.tensor.c2 m)) (sp y m).self_of_nhds
      (p.tensor.c2 m) (sp y m) n
  have f : (∑ k,boxGrad a (mixedCut a P P n) k y)=
      boxDensity y*divergence a (mixedCut a P P n) (coords y) :=
    (divergence_density ha (coords_chart m) (d n y m)).symm
  rw [e,f]
  ring

def radialSq (a : ℝ) (P : Field) (y : EulerShell) :=
  radialSymbol a P (coords y) ⬝ᵥ radialSymbol a P (coords y)

theorem radialSq_mem (ha : 0<a)
    (v : ∀ k i, MemLp (fun y => P (coords y) k i) 2 (metricEndVolume a a)) :
    Integrable (radialSq a P) (metricEndVolume a a) := by
  have h : Integrable (fun y => ∑ k,P (coords y) k 0*P (coords y) k 0) (metricEndVolume a a) :=
    integrable_finset_sum _ (fun k _ => (v k 0).integrable_mul (v k 0))
  have m : Measurable (fun y : EulerShell => (radialLength a y.1)⁻¹^2) := by
    unfold radialLength discRoot
    fun_prop
  have r (y) : radialSq a P y=(radialLength a y.1)⁻¹^2*
      ∑ k,P (coords y) k 0*P (coords y) k 0 := by
    simp only [radialSq,radialSymbol,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (radialLength a y.1)⁻¹*_*((radialLength a y.1)⁻¹*_)=_
    ring
  have u : radialSq a P=(fun y => (radialLength a y.1)⁻¹^2*
      ∑ k,P (coords y) k 0*P (coords y) k 0) := funext r
  rw [u]
  refine h.mono (m.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards [ae_box ha] with y u
  have b : profile a y.1 ≤ 1 := sub_le_self _ (div_nonneg (by positivity) (by positivity))
  have l : Real.sqrt (profile a y.1) ≤ 1 := (Real.sqrt_le_sqrt b).trans_eq Real.sqrt_one
  rw [norm_mul,radial_inverse ha u.1,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.sqrt_nonneg _) l)

end Ricci5.EguchiHanson.AngularForms.FrameJet
