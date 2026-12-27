import Ricci5.KummerBoltRateUnit

/-! # Uniform control of arbitrary pairs of metric unit vectors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
open Kummer.PeriodFrame (magnitude)
open CapScale (dilate)
open AxialRate (velocity accel)
open CapLimit (place jac Model)
variable {V : ALE.Spin} {x y : E} {p q : C2} {Q r s t u a b M T : ℝ}
   {d : Bool} {F : Fibre} {U : Bool → J → Field} {z : Y}

variable [FlatShape]

def Test (V : ALE.Spin) (p : C2) (F : Fibre) (M : ℝ) : Prop :=
  ∀ ⦃x y : E⦄, mass V p x ≤ 1 → mass V p y ≤ 1 → |value F x y| ≤ M

omit [FlatShape] in
theorem cartesian (h : ∀ j, |F j| ≤ M) (n : 0 ≤ M)
    (a : ‖x‖ ≤ 8) (b : ‖y‖ ≤ 8) : |value F x y| ≤ 1600*M := by
  have g {x : E} (a : ‖x‖ ≤ 8) (i : Ix) : |x i| ≤ 8 := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans a
  have l (i j : Ix) : |x i * (F (key i j) * y j)| ≤ 8*(M*8) := by
    rw [abs_mul,abs_mul]
    gcongr
    · exact g a i
    · exact h _
    · exact g b j
  rw [value_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _ : Ix, ∑ _ : Ix, 8*(M*8)) (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => l i j)) ?_
  norm_num [Ix]
  linarith

theorem apply (h : Mark.Band V) (l : magnitude V = 1) (m : ‖p.1‖ ≤ 1)
    (e : ∀ j, |AxialRate.column (span p) j F| ≤ M) (n : 0 ≤ M) :
    Test V p F (1600*M) := by
  intro x y a b
  have u := cartesian (F:=assign (CapLens.frame (span p)) F) e n
    (norm_bound l m ((restore h p x).le.trans a)) (norm_bound l m ((restore h p y).le.trans b))
  have r (x : E) : CapLens.frame (span p) (CapLens.frame (span p)⁻¹ x) = x := by
    simpa only [inv_inv] using CapLens.inverse (inv_pos.mpr (pos p)) x
  rwa [assign_value,r,r] at u

theorem Test.swap {G : Fibre} (h : p.1 ≠ 0) (e : F = assign (jac p) G)
    (a : Test V (affineChange p) G M) : Test V p F M := by
  intro x y i j
  rw [e,assign_value]
  exact a ((change h V x).le.trans i) ((change h V y).le.trans j)

end Ricci5.BoltRate
