import Ricci5.KummerMetricDerivative
import Ricci5.KummerSmallDriftPath
import Ricci5.KummerPhysicalPath

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! First variation in the actual metric equation. The chart operators
and their inverses are differentiated in operator norm at the parameter.
The derivative source is recovered from the local coefficient rows. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder InverseVariation

variable {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ B K t : ℝ} {m : ℝ → ChartMetrics} {d : JetRows}

structure MetricVariation (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν α δ B : ℝ) (m : ℝ → ChartMetrics) (d : JetRows) (t : ℝ)
    (T : ℝ → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ)
    (D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α) : Prop where
  action : RepresentsVariation P p ν α δ d D
  solves : ∀ᶠ a in 𝓝 t, ‖T a‖ ≤ 2*B ∧ ∀ f u, MetricEquation (m a) u f ↔ u = T a f
  derivative : HasDerivAt T (-((T t).comp (D.comp (T t)))) t

namespace PhysicalSolver
variable (L : PhysicalSolver P ν α δ B)

theorem variation_of_drift_path (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1) (jet : HasJetVariation L.patch α δ m d t)
    {A : ℝ → WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α}
    (rep : ∀ᶠ a in 𝓝 t, RepresentsDrift P L.patch ν α δ (m a) (A a) ∧ ‖A a‖ * B ≤ 1/2) :
    ∃ D, HasDerivAt A D t ∧
      MetricVariation P L.patch ν α δ B m d t (fun a => L.perturbed (A a)) D := by
  obtain ⟨D,der,act⟩ := jet.derivative L.valid_patch hd le lo ha hb (rep.mono fun _ h => h.1)
  refine ⟨D,der,act,rep.mono (fun a h =>
    ⟨(L.perturbed_bound h.2).1,L.metric_solve_iff h.1 h.2⟩),?_⟩
  have sm := rep.self_of_nhds.2
  have reg := (perturbMap_contDiffAt (n:=1) L.solve (A t) L.norm_le sm).differentiableAt one_ne_zero
  have dt := reg.hasFDerivAt.comp_hasDerivAt t der
  rw [perturbMap_fderiv L.solve (A t) L.norm_le sm D] at dt
  exact dt

/-- The radius is independent of the parameter curve. Neither the drift
operator nor its derivative is part of the required input. -/
theorem nearby_variation (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1) (hk : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ {m : ℝ → ChartMetrics} {d : JetRows} {t : ℝ},
      (∀ᶠ a in 𝓝 t, NearbyMetric P L.patch α δ η K (m a) ∧
        DriftCompatible P L.patch ν α δ (m a)) →
      HasJetVariation L.patch α δ m d t →
      ∃ T D, MetricVariation P L.patch ν α δ B m d t T D := by
  obtain ⟨η,pos,H⟩ := L.drift_path lo ha hb hd le hk
  refine ⟨η,pos,?_⟩
  intro g w r near jet
  obtain ⟨A,rep⟩ := H near
  obtain ⟨D,_,ok⟩ := L.variation_of_drift_path lo ha hb hd le jet rep
  exact ⟨_,D,ok⟩

end PhysicalSolver

namespace MetricVariation
variable {T : ℝ → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ}
    {D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    {f : ℝ → TestSource P ν α} {f' : TestSource P ν α}
    (h : MetricVariation P p ν α δ B m d t T D)

include h in
theorem solution_deriv (hf : HasDerivAt f f' t) :
    HasDerivAt (fun a => T a (f a)) (T t (f' - D (T t (f t)))) t := by
  have v := h.derivative.clm_apply hf
  rw [neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,neg_add_eq_sub] at v
  rw [map_sub]
  exact v

include h in
theorem solution_equation (hf : HasDerivAt f f' t) :
    let u := T t (f t)
    let v := deriv (fun a => T a (f a)) t
    MetricEquation (m t) u (f t) ∧ MetricEquation (m t) v (f' - D u) ∧
      ‖v‖ ≤ 2*B * (‖f'‖ + ‖D‖ * (2*B * ‖f t‖)) := by
  obtain ⟨b,solve⟩ := h.solves.self_of_nhds
  dsimp only
  rw [(h.solution_deriv hf).deriv]
  refine ⟨(solve _ _).mpr rfl,(solve _ _).mpr rfl,?_⟩
  refine ((T t).le_of_opNorm_le b _).trans ?_
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans b)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((D.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((T t).le_of_opNorm_le b _) (norm_nonneg _))))

end MetricVariation
end Ricci5.Kummer.RealGeometry
