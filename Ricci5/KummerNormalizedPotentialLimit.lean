import Ricci5.KummerPotentialSeries

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local bounds for a summable series of smooth increments determine
one global potential after a single additive normalization. The first
two derivatives in a physical chart are the sums of the actual jets. -/
noncomputable section
open Set Metric Function Filter Topology
namespace Ricci5.Kummer.Variational
open Schauder

structure PotentialSeriesChart {X : Type*} [TopologicalSpace X] (u : ℕ → X → ℝ) (p : X) where
  chart : OpenPartialHomeomorph E X
  radius : ℝ
  center : E
  inner : center∈ball (0:E) radius
  represents : chart center=p
  domain : ball (0:E) radius⊆chart.source
  majorant : ℕ → ℝ
  summable : Summable majorant
  regular : ∀ n x, x∈ball (0:E) radius → ContDiffAt ℝ (⊤:ℕ∞) (u n ∘ chart) x
  first : ∀ n x, x∈ball (0:E) radius → ‖fderiv ℝ (u n ∘ chart) x‖≤majorant n
  second : ∀ n x, x∈ball (0:E) radius → ‖fderiv ℝ (fderiv ℝ (u n ∘ chart)) x‖≤majorant n

namespace PotentialSeriesChart
variable {X : Type*} [TopologicalSpace X] {u : ℕ → X → ℝ} {p : X}

theorem summable_near (P : PotentialSeriesChart u p) :
    ∃ s∈𝓝 p, ∀ y∈s, Summable (fun n => u n y-u n p) := by
  let e := P.chart
  have src : P.center∈e.source := P.domain P.inner
  have tar : p∈e.target := P.represents ▸ e.map_source src
  have org : e.symm p=P.center := (congrArg e.symm P.represents).symm.trans (e.left_inv src)
  let U := ball (0:E) P.radius
  have nhd : U∈𝓝 (e.symm p) := by rw [org]; exact isOpen_ball.mem_nhds P.inner
  refine ⟨e.target ∩ e.symm ⁻¹' U,inter_mem (e.open_target.mem_nhds tar) ((e.symm.continuousAt tar).preimage_mem_nhds nhd),?_⟩
  intro y hy
  obtain ⟨yt,yi⟩ := hy
  apply Summable.of_norm_bounded (P.summable.mul_right ‖e.symm y-P.center‖)
  intro n
  have bound := (convex_ball (0:E) P.radius).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (P.regular n x hx).differentiableAt (by norm_num)) (P.first n) P.inner yi
  change ‖u n (e (e.symm y))-u n (e P.center)‖≤_ at bound
  rw [e.right_inv yt,P.represents] at bound
  exact bound

end PotentialSeriesChart

def normalizedPotential {X : Type*} (u : ℕ → X → ℝ) (base x : X) := ∑' n, (u n x-u n base)

theorem normalizedPotential_base {X : Type*} (u : ℕ → X → ℝ) (base : X) : normalizedPotential u base base=0 := by
  simp [normalizedPotential]

theorem normalizedPotential_chart {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {u : ℕ → X → ℝ} (cover : ∀ y, Nonempty (PotentialSeriesChart u y)) (base : X)
    {p : X} (P : PotentialSeriesChart u p) :
    ContDiffOn ℝ 2 (normalizedPotential u base ∘ P.chart) (ball (0:E) P.radius) ∧
      ∀ x∈ball (0:E) P.radius,
        fderiv ℝ (normalizedPotential u base ∘ P.chart) x = ∑' n, fderiv ℝ (u n ∘ P.chart) x ∧
        fderiv ℝ (fderiv ℝ (normalizedPotential u base ∘ P.chart)) x =
          ∑' n, fderiv ℝ (fderiv ℝ (u n ∘ P.chart)) x := by
  let E₀ := P.chart
  let s := ball (0:E) P.radius
  let f (n : ℕ) (x : E) := u n (E₀ x)-u n base
  let g (n : ℕ) := fderiv ℝ (u n ∘ E₀)
  let H (n : ℕ) := fderiv ℝ (g n)
  have normed := summable_after_normalizing u base (fun y => (cover y).some.summable_near)
  have dv (n x) (hx : x∈s) : HasFDerivAt (f n) (g n x) x := by
    have h := ((P.regular n x hx).differentiableAt (by norm_num)).hasFDerivAt.sub_const (u n base)
    exact h
  have gs (n x) (hx : x∈s) : ContDiffAt ℝ (⊤:ℕ∞) (g n) x :=
    (P.regular n x hx).fderiv_right (m:=(⊤:ℕ∞)) (by simp)
  have dg (n x) (hx : x∈s) : HasFDerivAt (g n) (H n x) x :=
    ((gs n x hx).differentiableAt (by norm_num)).hasFDerivAt
  have ch (n) : ContinuousOn (H n) s := fun x hx =>
    ((gs n x hx).fderiv_right (m:=(⊤:ℕ∞)) (by simp)).continuousAt.continuousWithinAt
  have result := chart_potential_tsum (s:=s) (o:=P.center) isOpen_ball (convex_ball (0:E) P.radius).isPreconnected
    P.inner f g H dv dg ch P.summable P.summable P.first P.second (normed (E₀ P.center))
  refine ⟨result.1,fun x hx => ⟨(result.2 x hx).1.fderiv,?_⟩⟩
  have eqn : fderiv ℝ (normalizedPotential u base ∘ E₀)=ᶠ[𝓝 x] fun z => ∑' n, g n z := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact (result.2 z hz).1.fderiv
  exact (eqn.fderiv_eq (𝕜:=ℝ)).trans (result.2 x hx).2.fderiv

end Ricci5.Kummer.Variational
