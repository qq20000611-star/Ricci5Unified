import Ricci5.KummerBarrierProfile

/-! # Radial chain rule for the Eguchi–Hanson trace including both exceptional charts -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

open Ricci5.Kummer Ricci5.Kummer.CanonicalForm Ricci5.Kummer.CapMetric
open Ricci5.Kummer.EHMaximum Ricci5.Kummer.CapMetric.LineJet
variable {a b x y s : ℝ} {p v : C2}

variable [FlatShape]

theorem fibre_line (p v : C2) :
    HasJet (fun t : ℝ => fibreSquare (p+t • v)) 0 (fibreSlope p v) (fibreSecond p v) := by
  have w := (constant 1 0).add (normLine_jet p.1 v.1)
  have z := (normLine_jet p.2 v.2).mul (w.mul w)
  convert z using 1
  · funext t
    simp only [fibreSquare,CapMetric.weight,normLine,sq]
    rfl
  · simp [fibreSlope,normLine,CapMetric.weight]
    ring
  · simp [fibreSecond,normLine,CapMetric.weight]
    ring

omit [FlatShape] in
theorem slope_sq (p v : C2) :
    fibreSlope p v^2 + fibreSlope p (Complex.I • v)^2 =
      4*fibreSquare p * Complex.normSq (vertical p v) := by
  simp [fibreSlope,fibreSquare,vertical,coefficient,normSlope,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

theorem levi_chain {f : ℝ → ℝ} {d e : ℝ} (h : HasJet f (fibreSquare p) d e) (v : C2) :
    lineLevi (f ∘ fibreSquare) p v =
      d * lineLevi fibreSquare p v + e*fibreSquare p*Complex.normSq (vertical p v) := by
  have u (w : C2) := ((show HasJet f (fibreSquare (p+(0:ℝ) • w)) d e by simpa using h).comp
    (f:=fun t : ℝ => fibreSquare (p+t • w)) (x:=0)
    (fibre_line p w)).second
  simp only [lineLevi,Function.comp_apply,u,(fibre_line p v).second,
    (fibre_line p (Complex.I • v)).second]
  linear_combination e/4 * slope_sq p v

theorem lap_chain {f : ℝ → ℝ} {d e : ℝ} (h : HasJet f (fibreSquare p) d e) (a : ℝ) :
    lap a (f ∘ fibreSquare) p =
      d*(16*Q a p+8*fibreSquare p/Q a p) + e*(16*Q a p*fibreSquare p) := by
  rw [←lap_fibreSquare,lap,levi_chain h,levi_chain h,vertical_horizontal,
    vertical_fibre,Complex.normSq_zero,Complex.normSq_ofReal,lap]
  have z := weight_pos p.1
  field_simp
  ring

end Ricci5.Barrier
