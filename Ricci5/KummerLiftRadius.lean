import Ricci5.KummerConeBarrier
import Ricci5.KummerLiftFrame
import Ricci5.KummerPointBuffer
import Ricci5.KummerSignedPoint

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local lifts suffice to control the distance from the cone vertex.
The sign may be chosen separately at each point for this scalar estimate.
The argument does not presume a single branch on the full model ball. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Schauder Concentration CenteredCap

private theorem lift_radius_germ {p y a : C2} {i : Bool} (ha : lead i a ≠ 0)
    (hy : (point p y).2 ≠ 0) :
    (fun z => Real.sqrt (radiusSq (point p z))) =ᶠ[𝓝 y]
      (fun u => Real.sqrt (flatNorm u)) ∘ (signedLift i a ∘ point p) := by
  have c : Continuous (point p) := continuous_const.add (adapted p).tangent.continuous
  filter_upwards [c.snd.continuousAt.eventually_ne hy] with z hz
  have eq := (encode_pullbacks i (signedLift_lead ha (point p z))).1
  rw [encode_signedLift ha hz] at eq
  exact congrArg Real.sqrt eq

theorem lift_radius :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ {p : C2} {h : ℝ} {x : E},
      0 < h → h ≤ 1 → h ≤ capTestRadius p → x ∈ closedBall (0:E) h →
      1 ≤ radiusSq (location p x) →
      ∀ y ∈ ball (ComplexChart.physical x) (θ*h), 1/4 < radiusSq (point p y) := by
  obtain ⟨M, hm, frame⟩ := lift_frame_bound
  obtain ⟨θ, ht, ht1, barrier⟩ := cone_barrier (X:=C2) (M:=2*M) (by positivity)
  refine ⟨θ, ht, ht1, ?_⟩
  intro p h x hh h1 small hx base
  have c : Continuous (point p) := continuous_const.add (adapted p).tangent.continuous
  refine barrier (x:=ComplexChart.physical x) c base hh h1 ?_
  intro y hy far
  have nz : (point p y).2 ≠ 0 := by
    intro bad
    rw [radiusSq, bad, norm_zero, zero_mul] at far
    norm_num at far
  let a : C2 := (root (point p y).2, 0)
  have sq : (lead false a)^2 = (point p y).2 := root_sq _
  have ha : lead false a ≠ 0 := by
    intro bad
    exact nz (by rw [← sq, bad]; norm_num)
  have cut : (point p y).2 / (lead false a)^2 ∈ Complex.slitPlane := by
    rw [sq]
    exact relative_slit (by rw [sub_self, norm_zero]; exact norm_pos_iff.mpr nz)
  let F := signedLift false a ∘ point p
  have hl : lead false (F y) ≠ 0 := signedLift_lead ha _
  have eq : encodeFlat false (F y) = point p y := encode_signedLift ha nz
  have fn : 1/4 < flatNorm (F y) := by
    rw [← (encode_pullbacks false hl).1, eq]
    exact far
  obtain ⟨t, ht, site⟩ := point_buffer hx hy
  have atT : location p t = encodeFlat false (F y) := by rw [eq, location, site]
  have bound : ‖fderiv ℂ F y‖ ≤ M :=
    frame small ht hl fn.le atT (signedLift_point_deriv ha cut)
  have b : ‖(fderiv ℂ F y).restrictScalars ℝ‖ ≤ M :=
    ContinuousLinearMap.opNorm_le_bound _ hm.le fun u =>
      (fderiv ℂ F y).le_of_opNorm_le bound u
  obtain ⟨d, db⟩ := sqrt_flatNorm_bound ((by norm_num : (0:ℝ) < 1/4).trans fn)
  have df : DifferentiableAt ℂ F y := (signedLift_point_analytic cut).differentiableAt (by simp)
  have der := (d.hasFDerivAt.comp y (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
    (lift_radius_germ ha nz)
  refine ⟨der.differentiableAt, ?_⟩
  rw [der.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul db b (norm_nonneg _) (by norm_num))

end Ricci5.Kummer.RealGeometry
