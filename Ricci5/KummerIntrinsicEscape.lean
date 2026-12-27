import Ricci5.KummerIntrinsicProbe
import Ricci5.ShiftedSliceBianchi

/-! # Gauss blow-up for a moving family, including changes away from the fibre -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry
open scoped ContDiff Matrix
variable {T : ℝ} {A G : ℝ → MetricField} {x : ℝ → Space5} {a : ℝ → ℝ}

theorem Matches.sectional {H B : MetricField} {u : Space5} (m : Matches H B u) (r : ℝ) :
    coordinateSectional (radialPull r (rawFibre H u r)) (samplePoint 1) 0 1 =
    coordinateSectional (radialPull r (rawFibre B u r)) (samplePoint 1) 0 1 := by
  let f (y : Space4) : Space4 := fun i => (u i.succ - samplePoint r i) + dilateRadius r y i
  have hf : Continuous f := by unfold f dilateRadius; fun_prop
  have hp : f (samplePoint 1) = tailCov u := by
    ext i
    fin_cases i <;> simp [f, dilateRadius, radialFactor, samplePoint, tailCov]
    ring
  have he : radialPull r (rawFibre H u r) =ᶠ[𝓝 (samplePoint 1)] radialPull r (rawFibre B u r) := by
    have e := m.induced
    rw [← hp] at e
    filter_upwards [hf.continuousAt.eventually e] with y hy
    ext i j
    exact congrArg (fun N : Mat4 => radialFactor r i * radialFactor r j * N i j) hy
  simp only [coordinateSectional, ShiftedSlice.riemann_germ he, he.eq_of_nhds]

theorem Probe.escape (b : Probe T A x a)
    (m : ∀ᶠ t in 𝓝[<] T, Matches (A t) (G t) (x t)) :
    Tendsto (fun t => LocalMetric.riemannNorm (G t) (x t)) (𝓝[<] T) atTop := by
  refine gauss_curvature_blowup (ambient := fun t => ambientPlane (G t) (x t))
    (by norm_num : (-(1/32):ℝ) ≠ 0) b.shrink b.positive b.limit
    b.shape.1 b.shape.2.1 b.shape.2.2 ?_ (m.mono fun _ h => sampled_norm h.regular)
  filter_upwards [m,b.positive] with t h p
  unfold core
  rw [h.sectional, h.second]
  exact sampled_gauss h.regular p

theorem Probe.blowup (b : Probe T A x a) (m : ∀ᶠ t in 𝓝[<] T, RegularAt (A t) (x t)) :
    Tendsto (fun t => LocalMetric.riemannNorm (A t) (x t)) (𝓝[<] T) atTop :=
  b.escape (m.mono fun _ h => ⟨h, EventuallyEq.rfl, rfl⟩)

end Ricci5.Intrinsic
