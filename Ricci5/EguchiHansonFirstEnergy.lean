import Ricci5.EguchiHansonSelfCut
import Ricci5.EguchiHansonEnergyFatou

/-! A complete-end Caccioppoli estimate in the L² graph norm.
The hypothesis on the contracted first covariant jet is removed. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open Ricci5.EguchiHanson.Link
variable {a : ℝ} {P H : Field}

open Ricci5.Kummer.Radial

theorem selfCut_lower {M : ℝ} (b : ∀ t, |deriv cutoff t|≤M) (a : ℝ) (P : Field)
    (n : ℕ) (k : Fin 4) (y : EulerShell) :
    (exhaust n y*delta a P (coords y) k)^2 ≤ selfCut a P n y+
      (|operatorPair a P P y|+8*M^2*radialSq a P y) := by
  have w : |exhaustSlope n y|≤M := by
    rw [exhaustSlope,abs_div,abs_of_pos (by positivity : 0<(n+1:ℝ))]
    exact (div_le_self (abs_nonneg _) (by simp)).trans (b _)
  have t := energy_lower (exhaust n y) (exhaustSlope n y) M
    (delta a P (coords y)) (radialSymbol a P (coords y)) w k
  have bd : |exhaust n y^2*operatorPair a P P y|≤|operatorPair a P P y| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (cutoff_nonneg _) (cutoff_le_one _))
  simp only [selfCut,cutoffPair,derivativePair,boundaryPair,radialSq]
  linarith only [t,(abs_le.mp bd).1]

theorem square_of_action (ha : 0<a) (p : NormalTensor a P) (sp : LeftOn a P)
    (v : ∀ k i, MemLp (fun y => P (coords y) k i) 2 (metricEndVolume a a))
    (w : ∀ k i, MemLp (fun y => tensorLichnerowicz a P (coords y) k i) 2
      (metricEndVolume a a)) : SquareField a P := by
  obtain ⟨M,_,b⟩ := exists_derivative_bound
  have i : Integrable (operatorPair a P P) (metricEndVolume a a) := by
    unfold operatorPair contract colDot
    exact integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
      (v k j).integrable_mul (w k j)
  refine ⟨⟨p⟩,sp,v,w,fun k => ?_⟩
  have c : ContinuousOn (fun y => delta a P (coords y) k) (regularBox a) := by
    intro y m
    exact ((delta_diff ha (coords_chart m) (p.tensor.c2 m) k).continuousAt.comp
      (x:=y) coords_cont.continuousAt).continuousWithinAt
  have h : AEStronglyMeasurable (fun y => delta a P (coords y) k) (metricEndVolume a a) := by
    rw [box_eq ha]
    exact (c.aestronglyMeasurable (μ:=volume) (open_box a).measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  exact square_fatou h (i.abs.add ((radialSq_mem ha v).const_mul (8*M^2)))
    (selfCut_mem ha p sp) (mixed_cut_zero ha p p sp sp)
    (fun n => ae_of_all _ (selfCut_lower b a P n k))

end Ricci5.EguchiHanson.AngularForms.FrameJet
