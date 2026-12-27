import Ricci5.KummerOrbitRoughEmbedding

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


set_option synthInstance.maxHeartbeats 160000
local instance instRoughCompositionTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {u : Labels}
  {F H : Labels × C2 → E}

structure SmoothSlice (F : Labels × C2 → E) (u : Labels) : Prop where
  diff : ∀ x ∈ modeBall, DifferentiableAt ℝ F (u,x)
  smooth : ContDiffOn ℝ ∞ (fun x => F (u,x)) modeBall
  first : ∀ v : Labels × C2, ContDiffOn ℝ ∞ (fun x => fderiv ℝ F (u,x) v) modeBall

theorem SmoothSlice.of_smooth (h : ∀ x : C2, ContDiffAt ℝ ∞ F (u,x)) : SmoothSlice F u := by
  have i (x : C2) : ContDiffAt ℝ ∞ (fun y : C2 => (u,y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ⟨fun x _ => (h x).differentiableAt (by simp),
    fun x _ => ((h x).comp x (i x)).contDiffWithinAt,fun v x _ =>
      ((((h x).fderiv_right (m:=∞) (by simp)).comp x (i x)).clm_apply
        (contDiffAt_const (c:=v))).contDiffWithinAt⟩

theorem SmoothSlice.add (a : SmoothSlice F u) (b : SmoothSlice H u) : SmoothSlice (F+H) u := by
  refine ⟨fun x hx => (a.diff x hx).add (b.diff x hx),a.smooth.add b.smooth,?_⟩
  intro v
  apply ((a.first v).add (b.first v)).congr
  intro x hx
  exact DFunLike.congr_fun ((a.diff x hx).hasFDerivAt.add (b.diff x hx).hasFDerivAt).fderiv v

theorem SmoothSlice.post (a : SmoothSlice F u) {g : E → G}
    (sm : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ g (F (u,x))) : SmoothSlice (g ∘ F) u := by
  refine ⟨fun x hx => ((sm x hx).differentiableAt (by simp)).comp _ (a.diff x hx),
    fun x hx => ((sm x hx).comp x (a.smooth.contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt,?_⟩
  intro v
  have c : ContDiffOn ℝ ∞ (fun x => fderiv ℝ g (F (u,x))) modeBall := fun x hx =>
    (((sm x hx).fderiv_right (m:=∞) (by simp)).comp x
      (a.smooth.contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
  apply (c.clm_apply (a.first v)).congr
  intro x hx
  rw [fderiv_comp _ ((sm x hx).differentiableAt (by simp)) (a.diff x hx)]
  rfl

theorem SmoothSlice.congr (a : SmoothSlice F u) (e : ∀ x ∈ modeBall, H =ᶠ[𝓝 (u,x)] F) :
    SmoothSlice H u :=
  ⟨fun x hx => (a.diff x hx).congr_of_eventuallyEq (e x hx),
    a.smooth.congr (fun x hx => (e x hx).self_of_nhds),fun v =>
      (a.first v).congr (fun x hx => DFunLike.congr_fun (e x hx).fderiv_eq v)⟩

end Ricci5.Kummer.Forms.IndependentMarking
