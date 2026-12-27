import Ricci5.EguchiHansonRadialSymbol
import Ricci5.EguchiHansonStationaryTest

/-! Stationary anti-self-dual forms on the Eguchi–Hanson end.
Local weak testing and ALE derivative bounds imply classical exterior
closedness and square integrability, with no asymptotic expansion. -/
noncomputable section
open MeasureTheory
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf Ricci5.EguchiHanson.PeriodForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {F : Components} {W U : EulerShell → H} {a C K : ℝ}

/-- A frame for three-forms in the exterior of the unit sphere. W is
dF and U is dr ∧ F. Interior values may be computed in a different chart. -/
structure EndFrame (F : Components) (W U : EulerShell → H) (K : ℝ) where
  frame : EulerShell → ThreeCoeffs →L[ℝ] H
  faithful : ∀ y, 1<y.1 → Function.Injective (frame y)
  uniform : ∀ y, 1≤y.1 → ‖frame y‖≤K
  field : ∀ y, 1<y.1 → W y=frame y (curl F (polarLift y))
  symbol : ∀ y, 1≤y.1 → U y=frame y (radialSymbol F (polarLift y))

theorem EndFrame.squared (e : EndFrame F W U K) (jets : ∀ i j, EndJets (F i j) C)
    (n : ℕ) (y : EulerShell) (hy : 1<y.1) : squaredTest W U n y=
    e.frame y (curl (fun i j x => (exhaust n (radius x,y.2))^2*F i j x) (polarLift y)) := by
  have pos : 0<y.1 := by linarith
  have rad : radius (polarLift y)=y.1 := by rw [radius,polarLift_mass,Real.sqrt_sq pos.le]
  have hm : 1<mass (polarLift y) := by rw [polarLift_mass]; nlinarith
  have hd : HasDerivAt (fun t => exhaust n (t,y.2)^2)
      (2*exhaust n y*exhaustSlope n y) (radius (polarLift y)) := by
    rw [rad]
    simpa using! (exhaust_hasDerivAt n y).pow 2
  rw [curl_product (fun i j => ((jets i j).smooth _ hm.le).differentiableAt (by norm_num)) hd
    (by linarith : 0<mass (polarLift y)),rad,map_add,map_smul,map_smul,squaredTest,e.field _ hy,
    e.symbol _ hy.le]

theorem stationary_end (ha : 0<a) (ha1 : a≤1) (hk : 0≤K)
    (jets : ∀ i j, EndJets (F i j) C) (even : EvenEnd F)
    (e : EndFrame F W U K) (test : StationaryTest a W U) :
    (∀ᵐ y ∂metricEndVolume a a, W y=0) ∧ ClosedEnd F ∧
      (∀ i j x r, 1<r → mass x=r^2 → |F i j x|≤(16*(1024*C)/3)/r^3) ∧
      (∀ R, 1≤R → ∀ i j, MemLp (F i j ∘ polarLift) 2 (metricEndVolume a R)) := by
  have hc := (jets 0 0).pos
  have bound (y : EulerShell) (hy : 1≤y.1) : ‖U y‖≤(K*(6*C))/y.1^2 := by
    rw [e.symbol y hy]
    apply ((e.frame y).le_of_opNorm_le (e.uniform y hy) _).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (radialSymbol_bound jets hy (polarLift_mass y)) hk
  have zero := test.vanish ha (by positivity) bound
  have closed : ClosedEnd F := by
    apply closed_of_ae jets even ha ha1
    filter_upwards [zero] with y hz hy
    apply e.faithful y hy
    rw [←e.field y hy,hz,map_zero]
  exact ⟨zero,closed,fun i j _ _ hr hx => closed_end_decay (fun u v => (jets u v).angular)
    closed i j hr hx,fun _ hR => closed_end_L2_of_jets jets closed ha (ha1.trans hR) hR⟩

end Ricci5.Kummer.FlatCone.Exterior
