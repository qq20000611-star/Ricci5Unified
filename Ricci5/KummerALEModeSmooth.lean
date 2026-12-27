import Ricci5.KummerALEPullback
import Ricci5.KummerALEBox

/-! # Smoothness of the three actual compact insertions in both affine caps -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

variable [FlatShape]

theorem angular_smooth (d : Bool) :
    ContDiff ℝ ∞ (fun w : C2 × C2 => orientedAngular d w.1 w.2) := by
  have c : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have v : ContDiff ℝ ∞ (fun w : C2 × C2 => vertical w.1 w.2) := by
    unfold vertical CapMetric.coefficient
    simp only [complex_weight]
    fun_prop
  have y : ContDiff ℝ ∞ (fun w : C2 × C2 => (CapMetric.weight w.1.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (CapMetric.weight_smooth.comp (contDiff_fst.comp contDiff_fst))
  have j := y.inv (fun p => by exact_mod_cast (CapMetric.weight_pos p.1.1).ne')
  have g : ContDiff ℝ ∞ (fun w : C2 × C2 => angularPair w.1 w.2) := by
    simp only [angularPair,div_eq_mul_inv]
    exact ((contDiff_fst.comp contDiff_snd).mul v).mul j
  cases d
  · exact g.neg
  · exact g

theorem mode_smooth (h : 0 < b) (d : Bool) (u : Spin) :
    ContDiff ℝ ∞ (fun w : C2 × C2 => fibreMode d b u w.1 w.2) := by
  have f : ContDiff ℝ ∞ fibreSquare := by unfold fibreSquare; fun_prop
  have k : ContDiff ℝ ∞ (variationRate b) :=
    contDiff_const.div (contDiff_const.add f) (fun p =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (fibreSquare_nonneg p)).ne')
  have z := angular_smooth d
  exact ((k.comp contDiff_fst).mul
    ((contDiff_const.mul (Complex.imCLM.contDiff.comp z)).add
      (contDiff_const.mul (Complex.reCLM.contDiff.comp z)))).add
        (contDiff_const.mul (variation_smooth h))

def compactMode (d : Bool) (a : ℝ) (u : Spin) (p v : C2) :=
  coreCut a (Real.sqrt (momentum (a^2) p)) * fibreMode d (a^2) u p v

theorem compact_smooth (ha : 0 < a) (d : Bool) (u : Spin) :
    ContDiff ℝ ∞ (fun w : C2 × C2 => compactMode d a u w.1 w.2) := by
  have h := sq_pos_of_pos ha
  have f : ContDiff ℝ ∞ fibreSquare := by unfold fibreSquare; fun_prop
  have k : ContDiff ℝ ∞ (momentum (a^2)) :=
    (contDiff_const.add f).sqrt (fun p =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (fibreSquare_nonneg p)).ne')
  exact ((cut_smooth a).comp ((k.sqrt (fun p => (momentum_pos h p).ne')).comp contDiff_fst)).mul
    (mode_smooth h d u)

theorem compact_change (ha : 0 < a) (h : p.1 ≠ 0) (d : Bool) (u : Spin) (j : C2) :
    compactMode (!d) a u (affineChange p) (fderiv ℂ affineChange p j) =
      compactMode d a u p j := by
  simp only [compactMode,momentum,EHMaximum.fibreSquare_change h,fibreMode_change (sq_pos_of_pos ha) h]

theorem pull_trim (ha : 0 < a) (h : x ∈ chart a) (u : Spin) (j : Space4) :
    let V := eulerJac a x *ᵥ j
    V ⬝ᵥ (trimmed a u (fromEuler a x) *ᵥ V) =
      compactMode false a u (eulerPoint a x) (eulerTangent a x j) := by
  dsimp only
  rw [trimmed,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,pull_TT ha h,
    compactMode,euler_momentum ha h,Real.sqrt_sq (ha.trans h.1).le]
  rw [show fromEuler a x 0 = discRoot a (x 0) from rfl,to_from_rad ha h.1]

end Ricci5.ALE
