import Ricci5.KummerSignedPoint
import Ricci5.KummerPointSlit
import Ricci5.KummerPointBuffer
import Ricci5.KummerLiftFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Lift an entire centered complex ball in one branch with the
prescribed initial value. The derivative bound comes from the cap and
lifted cometrics and is independent of the lead component. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Schauder Concentration CenteredCap

theorem lift_ball :
    ∃ M : ℝ, 0 < M ∧ ∀ {p : C2} {h ρ : ℝ} {x : E} {i : Bool} {a : C2},
      h ≤ capTestRadius p → x ∈ closedBall (0:E) h → ρ ≤ h → lead i a ≠ 0 →
      location p x = encodeFlat i a →
      (∀ y ∈ ball (ComplexChart.physical x) ρ, 1/4 < radiusSq (point p y)) →
      ∃ F : C2 → C2, F (ComplexChart.physical x) = a ∧
        ∀ y ∈ ball (ComplexChart.physical x) ρ, lead i (F y) ≠ 0 ∧
          point p y = encodeFlat i (F y) ∧
          (fderiv ℂ (encodeFlat i) (F y)).comp (fderiv ℂ F y) = (adapted p).tangent ∧
          DifferentiableAt ℂ F y ∧ DifferentiableAt ℂ (fderiv ℂ F) y ∧
          ‖fderiv ℂ F y‖ ≤ M := by
  obtain ⟨M,hM,bound⟩ := lift_frame_bound
  refine ⟨M,hM,?_⟩
  intro p h ρ x i a small hx rad ha center inner
  let X := ComplexChart.physical x
  let F := signedLift i a ∘ point p
  change point p X = encodeFlat i a at center
  have nz (z : C2) (hz : z ∈ ball X ρ) : (point p z).2 ≠ 0 := by
    intro e
    have pos := inner z hz
    rw [radiusSq,e,norm_zero,zero_mul] at pos
    norm_num at pos
  refine ⟨F,?_,?_⟩
  · change signedLift i a (point p X) = a
    rw [center,signedLift_center ha]
  intro y hy
  have slit : (point p y).2 / (lead i a)^2 ∈ Complex.slitPlane := by
    have rel := point_slit nz hy
    rw [center] at rel
    exact rel
  have smooth : ContDiffAt ℂ ⊤ F y := signedLift_point_analytic slit
  have frame : (fderiv ℂ (encodeFlat i) (F y)).comp (fderiv ℂ F y) =
      (adapted p).tangent := signedLift_point_deriv ha slit
  have lead_ne : lead i (F y) ≠ 0 := signedLift_lead ha _
  have eq : point p y = encodeFlat i (F y) := (encode_signedLift ha (nz y hy)).symm
  refine ⟨lead_ne,eq,frame,smooth.differentiableAt (by simp),
    (smooth.fderiv_right (m:=(⊤ : ℕ∞)) (by simp)).differentiableAt (by simp),?_⟩
  obtain ⟨t,ht,et⟩ := point_buffer hx (ball_subset_ball rad hy)
  have lo := inner y hy
  rw [eq,(encode_pullbacks i lead_ne).1] at lo
  exact bound small ht lead_ne lo.le (by rw [location,et,eq]) frame

end Ricci5.Kummer.RealGeometry
