import Ricci5.KummerEchoSignal

/-! # Homogeneity of all three metric variations on the resolved chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Insertion

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt Kummer.CapScale
open PeriodFrame (lift magnitude)
open ALE (Spin)
open CapWrite (put axes emission)
variable [FlatShape] {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

theorem angular (r : ℝ) (p i : C2) (d : Bool) :
    orientedAngular d (dilate r p) (dilate r i) = (r^2:ℝ) • orientedAngular d p i := by
  have e : angularPair (dilate r p) (dilate r i) = (r^2:ℝ) • angularPair p i := by
    rw [angularPair,dilate_vertical,angularPair]
    change i.1 * ((r^2:ℝ) • vertical p i) / (weight p.1:ℂ) = _
    simp only [Complex.real_smul]
    ring
  cases d <;> simp [orientedAngular,e]

theorem rate (h : 0 < r) (b : ℝ) (p : C2) :
    variationRate (r^2*b) (dilate r p) = (r^2)⁻¹ * variationRate b p := by
  rw [variationRate,variationRate,fibreSquare,fibreSquare,←radiusSq_square,←radiusSq_square,dilate_radius,mul_pow,
    mul_pow,←mul_add]
  field_simp

theorem variation_eq (h : 0 < r) (b : ℝ) (p i : C2) :
    variation (r^2*b) (dilate r p) (dilate r i) = variation b p i := by
  rw [variation,variation,rate h,Mark.dilate_momentum,dilate_vertical]
  simp only [dilate,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  field_simp

theorem mode (h : 0 < r) (d : Bool) (b : ℝ) (u : Spin) (p i : C2) :
    ALE.fibreMode d (r^2*b) u (dilate r p) (dilate r i) = ALE.fibreMode d b u p i := by
  simp only [ALE.fibreMode,angular,rate h,variation_eq h,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  field_simp

end Ricci5.Insertion
