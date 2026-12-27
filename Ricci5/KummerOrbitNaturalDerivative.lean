import Ricci5.KummerOrbitNaturalFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


private theorem inverse_derivative {F G : Labels → Labels} {u : Labels}
    (df : DifferentiableAt ℝ F u) (dg : DifferentiableAt ℝ G (F u))
    (inv : G ∘ F =ᶠ[𝓝 u] id) :
    (fderiv ℝ G (F u)).comp (fderiv ℝ F u) = ContinuousLinearMap.id ℝ Labels := by
  rw [← fderiv_comp u dg df,inv.fderiv_eq,fderiv_id]

variable {a d : ℝ} {p : Labels} {K : ℕ → ℝ} {F : Labels → Labels}

theorem PeriodCoordinates.inverse_derivatives (h : PeriodCoordinates a p d K F)
    {u : Labels} (hu : u ∈ ball (0:Labels) d) :
    let L := fderiv ℝ F u
    let J := fderiv ℝ (periodInverse a p) (F u)
    J.comp L = ContinuousLinearMap.id ℝ Labels ∧
      L.comp J = ContinuousLinearMap.id ℝ Labels := by
  obtain ⟨e,rfl,eg,src,_,sm⟩ := h.chart
  rw [← eg] at sm ⊢
  have hs : u ∈ e.source := src.symm ▸ hu
  have ht := e.map_source hs
  have df := (h.analytic u hu).differentiableAt (by simp)
  have dg := (sm _ ht).differentiableAt (by simp)
  refine ⟨inverse_derivative df dg ?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds hs] with x hx using e.left_inv hx
  · have df' : DifferentiableAt ℝ e (e.symm (e u)) := by rwa [e.left_inv hs]
    have ans := inverse_derivative dg df' (by
      filter_upwards [e.open_target.mem_nhds ht] with x hx using e.right_inv hx)
    rwa [e.left_inv hs] at ans

theorem PeriodCoordinates.derivative_error (h : PeriodCoordinates a p d K F)
    {u : Labels} (hu : u ∈ ball (0:Labels) d) :
    ‖fderiv ℝ F u - a^2 • ContinuousLinearMap.id ℝ Labels‖ ≤ K 1 * a^6 := by
  have hr : HasFDerivAt (relativePeriod a p) (a^2 • ContinuousLinearMap.id ℝ Labels) u :=
    ((hasFDerivAt_id (𝕜:=ℝ) u).const_add p).const_smul (a^2)
  have b := h.jets u hu 1
  rw [norm_iteratedFDeriv_one, fderiv_sub ((h.analytic u hu).differentiableAt (by simp))
    hr.differentiableAt, hr.fderiv] at b
  exact b


theorem PeriodCoordinates.distortion (h : PeriodCoordinates a p d K F)
    {u v : Labels} (hu : u ∈ ball (0:Labels) d) (hv : v ∈ ball (0:Labels) d) :
    |dist (F u) (F v) - a^2 * dist u v| ≤ K 1 * a^6 * dist u v := by
  have b := (convex_ball (0:Labels) d).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=F - relativePeriod a p)
    (fun z hz => ((h.analytic z hz).differentiableAt (by simp)).sub
      ((relativePeriod_smooth a p).differentiable (by simp) z))
    (fun z hz => by simpa only [norm_iteratedFDeriv_one] using h.jets z hz 1) hv hu
  have e : (F - relativePeriod a p) u - (F - relativePeriod a p) v =
      F u - F v - a^2 • (u-v) := by
    change F u - a^2 • (p+u) - (F v - a^2 • (p+v)) = _
    rw [smul_add,smul_add,smul_sub]
    abel
  rw [e] at b
  simpa only [dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)] using
    (abs_norm_sub_norm_le (F u - F v) (a^2 • (u-v))).trans b

end Ricci5.Kummer.Forms.IndependentMarking
