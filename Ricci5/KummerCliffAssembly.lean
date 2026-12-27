import Ricci5.KummerCliffObservation
import Ricci5.KummerCliffZoom

/-! # Convergence of the full second jet of the induced and rescaled metric -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open BaseMetric (placed tangent height lateral Good)
open Canvas (Room frame decode sample point plate)
open AxialFamily (patch fits)
open HeatGauge (eu)
open AtlasHeat Parametrix
open Nonlinear (Solution)
open Epoch (stop region perturb law chart)
variable [FlatShape] {L : Kummer.Main.Setup} {l t : ℝ} {A : Site} {z : Y} {x : Space5}
open EguchiHanson LocalMetric AdaptedGeometry
open Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
variable {s₀ : Solution L l} {p q : C2} {r : ℝ} {v : Spin} {i j : Fin 4}
open Outside (duration duration_pos)
open Epoch (input)
variable {θ : ℝ} {u : Space4}
open Kummer.CapScale (dilate)
open Spatial (unit)
open Nonlinear (order)

def remainder (s₀ : Solution L l) (t : ℝ) (u : Space4) : Mat4 :=
  Matrix.of fun i j => perturbation s₀ t u (key i.succ j.succ)

def budget (s₀ : Solution L l) (t : ℝ) :=
  |amplitude s₀ t| * (loss L * Safety.budget l)

theorem perturb_estimate (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) :
    JetBoundAt 0 (remainder s₀ t) (budget s₀ t) := by
  constructor
  · intro i j
    obtain ⟨τ,F,m,h,a⟩ := observe s₀ d (key i.succ j.succ)
    change ContDiffAt ℝ 2 (fun u => perturbation s₀ t u (key i.succ j.succ)) 0
    simp only [a]
    exact contDiffAt_const.mul (smooth_test m h L)
  intro op i j
  obtain ⟨τ,F,m,h,a⟩ := observe s₀ d (key i.succ j.succ)
  change |op.eval (fun u => perturbation s₀ t u (key i.succ j.succ)) 0| ≤ _
  simp only [a]
  rw [eval_scale,abs_mul]
  exact mul_le_mul_of_nonneg_left (bounded_test m h L op) (abs_nonneg _)

theorem budget_limit (s₀ : Solution L l) : Tendsto (budget s₀) (𝓝[<] stop L) (𝓝 0) := by
  simpa using! (amplitude_limit s₀).abs.mul_const (loss L * Safety.budget l)

omit [FlatShape] in
theorem no_error : JetBoundAt (0:Space4) (fun _ => (0:Mat4)) 0 := by
  refine ⟨fun _ _ => contDiffAt_const,?_⟩
  intro op i j
  have e (i : Fin 4) : partialDeriv (fun _ : Space4 => (0:ℝ)) i = fun _ => 0 := by
    funext u; rw [partialDeriv_const]
  cases op <;> simp [SpatialJet.eval,e]

theorem assembled (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) (w : magnitude v = 1) :
    rescaled L.z (mass s₀ t) (lifted s₀ t) =ᶠ[𝓝 0] fun u => model v u + remainder s₀ t u := by
  have a : ∀ᶠ u : Space4 in 𝓝 0, ∀ i j : Fin 4,
      rescaled L.z (mass s₀ t) (lifted s₀ t) u i j =
        model v u i j + perturbation s₀ t u (key i.succ j.succ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => splitting s₀ d w i j
  filter_upwards [a] with u h
  exact Matrix.ext (fun i j => h i j)

theorem convergence (s₀ : Solution L l) (h : Mark.Band v) (w : magnitude v = 1) :
    MetricTwoJetLimit (𝓝[<] stop L) (fun _ => 0) 0
      (fun t => rescaled L.z (mass s₀ t) (lifted s₀ t)) (model v) := by
  refine MetricTwoJetLimit.of_weighted_assembly (e:=remainder s₀) (h:=fun _ _ => (0:Mat4))
    (b:=budget s₀) (c:=fun _ => 0) (regular h 0).smooth ?_
    ((late L).mono fun _ d => perturb_estimate s₀ d) (Eventually.of_forall fun _ => no_error)
    (budget_limit s₀) tendsto_const_nhds
  filter_upwards [late L] with t d
  simpa using assembled s₀ d w

end Ricci5.Cliff
