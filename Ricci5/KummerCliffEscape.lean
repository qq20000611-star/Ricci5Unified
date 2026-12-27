import Ricci5.KummerCliffObstruction
import Ricci5.KummerChannelEndpoint

/-! # A nonsimple limit curvature form forces escape in the welded atlas -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open scoped Matrix
variable {z r : ℝ} {g h : MetricField} {x : Space5}
  {F : Space5 → Space5} {A B : Space4 → Mat4}

open Intrinsic Channel

theorem approx_germ {b : PairForm} (e : A =ᶠ[𝓝 0] B) (a : Approx B r b) :
    Approx A r b := by
  refine ⟨a.zero,fun i j => ?_⟩
  simpa only [image,lowered,ShiftedSlice.riemann_germ e,e.eq_of_nhds,area] using! a.estimates i j

theorem compare (l : Low g h F (chartPoint z)) (v : Tangential g z 0) (k : 0 < r) :
    ∃ b, Approx (rescaled z r g) (r^2 * riemannNorm h (F (chartPoint z))) b := by
  obtain ⟨G,f,j,c,m⟩ := l.located_slice v
  have u : Tendsto (axisMap 0 (weights r)) (𝓝 0) (𝓝 0) := by
    simpa only [origin] using (axisMap_smooth 0 (weights r)).continuous.tendsto 0
  have a : induced g z =ᶠ[𝓝 0] induced G z := j.induced
  have e : rescaled z r g =ᶠ[𝓝 0] rescaled z r G := by
    filter_upwards [u.eventually a] with x q
    simp only [rescaled,axisPull,q]
  obtain ⟨b,d⟩ := approximate (z:=z) j.regular k
  refine ⟨b,approx_germ e ?_⟩
  rw [chartPoint,c.riemannNorm,m] at d
  exact d

variable {X : Type*} [TopologicalSpace X] {T α : ℝ} {a : ℝ → ℝ}
  {H : ℝ → MetricField} {d : RawAtlas X T α (Ioo 0 T)}

theorem singular (w : Window d H (fun _ => chartPoint z))
    (k : ∀ᶠ t in 𝓝[<] T, 0 < a t) (e : Tendsto a (𝓝[<] T) (𝓝 0))
    (v : ∀ᶠ t in 𝓝[<] T, Tangential (H t) z 0)
    (j : MetricTwoJetLimit (𝓝[<] T) (fun _ => 0) 0 (fun t => rescaled z (a t) (H t)) A)
    (p : (A 0).PosDef) (n : plucker (image A) ≠ 0) :
    World.Escape d.atlas T := by
  intro C
  have u : Tendsto (fun t => a t ^ 2 * C) (𝓝[<] T) (𝓝 0) := by
    simpa using (e.pow 2).mul_const C
  filter_upwards [w.meets,k,v,obstruction j p n u] with t g h q m
  obtain ⟨B,b,f,l,s⟩ := g
  refine ⟨B,b,f (chartPoint z),l,le_of_not_gt fun r => ?_⟩
  obtain ⟨c,D⟩ := compare s q h
  exact m ⟨(_,c),mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _),
    mul_le_mul_of_nonneg_left r.le (sq_nonneg _),D⟩

end Ricci5.Cliff
