import Ricci5.KummerB3MultiplierBound

/-! # C¹ multiplication on the bundle implies differentiation in operator norm -/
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

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {t : ℝ}
  {W : ℝ → X → Mat → Mat}

/-- Compact family of local frames, with the unit input included in
the parameter. No assertion on a Hilbert-space derivative is needed. -/
structure Multiplication (K : Type*) [TopologicalSpace K] (W : ℝ → X → Mat → Mat) (t : ℝ) where
  key : X → Mat → K
  f : ℝ → K → Mat
  local_eq : ∀ᶠ s in 𝓝 t, ∀ x A, W s x A = magnitude A • f s (key x A)
  cont : ∀ i j, CompactRate (fun s y => f s y i j) t

namespace Multiplication
variable (p : Multiplication K W t)
include p

omit [MeasurableSpace X] in
theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝[≠] t, ∀ a ∈ U, ∀ b ∈ U, ∀ x A i j,
      |slope (fun r => W r x A i j) t a - slope (fun r => W r x A i j) t b| ≤ ε*magnitude A := by
  choose S hS e using fun i j => (p.cont i j).secants he
  let U := {s | (∀ x A, W s x A = magnitude A • p.f s (p.key x A)) ∧ ∀ i j, s ∈ S i j}
  have hu : U ∈ 𝓝[≠] t :=
    inter_mem (mem_nhdsWithin_of_mem_nhds p.local_eq)
      (eventually_all.mpr fun i => eventually_all.mpr fun j => hS i j)
  refine ⟨U,hu,fun a ha b hb x A i j => ?_⟩
  have z (s) (hs : s ∈ U) : slope (fun r => W r x A i j) t s =
      slope (fun r => p.f r (p.key x A) i j) t s*magnitude A := by
    rw [slope_def_field,slope_def_field,hs.1,p.local_eq.self_of_nhds]
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  rw [z a ha,z b hb,← sub_mul,abs_mul,abs_of_nonneg (magnitude_nn A)]
  exact mul_le_mul_of_nonneg_right (e i j a (ha.2 i j) b (hb.2 i j) (p.key x A)) (magnitude_nn _)

theorem differentiable [CompleteSpace H] (F : FormSpace μ H) {G : ℝ → End H}
    (e : ∀ᶠ s in 𝓝 t, ∀ v, F.val (G s v) =ᵐ[μ] fun x => W s x (F.val v x)) :
    DifferentiableAt ℝ G t := by
  suffices c : Cauchy (map (slope G t) (𝓝[≠] t)) by
    obtain ⟨D,hD⟩ := cauchy_map_iff_exists_tendsto.mp c
    exact (hasDerivAt_iff_tendsto_slope.mpr hD).differentiableAt
  rw [Metric.cauchy_iff]
  refine ⟨by infer_instance,fun ε he => ?_⟩
  obtain ⟨U,hU,h⟩ := p.uniform (show 0 < ε/8 by positivity)
  let D := {s | ∀ v, F.val (G s v) =ᵐ[μ] fun x => W s x (F.val v x)}
  have z : U ∩ D ∈ 𝓝[≠] t := inter_mem hU (mem_nhdsWithin_of_mem_nhds e)
  refine ⟨slope G t '' (U ∩ D),image_mem_map z,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (F.multiplier (show 0 < ε/8 by positivity) ?_) (by linarith)
  intro v
  change ∀ᵐ x ∂μ, ∀ i j, |F.val (slope G t a v - slope G t b v) x i j| ≤ _
  filter_upwards [F.sub (slope G t a v) (slope G t b v),
    F.slope_entry e.self_of_nhds ha.2 v,F.slope_entry e.self_of_nhds hb.2 v] with x eq c d
  intro i j
  rw [eq,Matrix.sub_apply,c,d]
  exact h a ha.1 b hb.1 x (F.val v x) i j

end Multiplication

end Ricci5.Kummer.Projection.Tensor

