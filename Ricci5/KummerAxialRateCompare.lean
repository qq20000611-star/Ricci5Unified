import Ricci5.KummerAxialRateSlice

/-! # Agreement between the sampled axial seminorm and the central chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {U : J → Field} {F : Field} {x : E} {z : Y} {r s t u v h : ℝ} {i : Ix} {j : J}
  {P : Fibre →L[ℝ] ℝ} {q : C2}

open Kummer.Main SpanGauge
open Microscope (sample Focus atTime angle)
open CapScale (dilate)
open Panel (Stage)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {A : Tensor}
    {f : Focus a} {i₀ : Tip} {d₀ : Bool}

theorem positive (f : Focus a) (c : ℝ) (l : 0 < r) : 0 < price c f r :=
  div_pos l (Real.rpow_pos_of_pos f.pos _)

omit [FlatShape] in
theorem change_origin {T : ℝ} (l : 0 < r) (t : ℝ) (y : Y) :
    atTime t r (y.1-Reading.center T r t,y.2) = atTime (Reading.start T r t) r y := by
  simp only [atTime,Reading.center,mul_sub,mul_div_cancel₀ _ (sq_pos_of_pos l).ne']
  ring

theorem compare (c : ℝ) (A : Tensor) (j : J) (i₀ : Tip) (d₀ : Bool)
    (l : 0 < s) (h : lateral z.2 = dilate s q)
    (m : atTime t f.mass z ∈ Icc 0 a.T) :
    let g := sample f t f.mass z m
    let R := s*f.mass
    sampleField c A g R q i₀ d₀ j = test s z.1 (Reading.center a.T R g.t) z.2
      ((price c g R / price c f f.mass) • column s j)
      (Heart.view (price c f f.mass) t f.mass f.u i₀ d₀ A) := by
  intro g R
  funext y
  let y' : Y := (y.1-Reading.center a.T R g.t,y.2)
  rw [test,linear,smul_apply,smul_eq_mul]
  rw [apply_gain f.positive _ _ _ s A z y' j i₀ d₀ h,←mul_assoc,
      div_mul_cancel₀ _ (positive f c f.positive).ne']
  have H : atTime (atTime t f.mass z) (s*f.mass) y' = atTime (Reading.start a.T R g.t) R y :=
    change_origin (T:=a.T) (mul_pos l f.positive) (atTime t f.mass z) y
  rw [H]
  rfl

end Ricci5.AxialRate
