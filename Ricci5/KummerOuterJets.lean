import Ricci5.KummerOuterTranslate

/-! # Exact line derivatives and interchange identities for heat averages -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

def lift (b : ℝ) (F : Field) : Tower :=
  fun w z => (b^degree w)⁻¹ * avg b (jet R w) F z / μ₀

theorem lift_value (b : ℝ) (F : Field) : lift b F [] = approx b F := by
  funext z; simp [lift,approx]

def Coherent (U : Tower) := ∀ i w, Along i (U w) (U (i::w))

theorem lift_along (p : 0 < b) (h : Order F) : Coherent (lift b F) := by
  intro i w z
  refine (((avg_diff (bandR.kernel.jet w) h p i z).const_mul
    ((b^degree w)⁻¹)).div_const μ₀).congr_deriv ?_
  simp only [lift,degree_cons,jet_cons,pow_add,mul_inv]
  ring

theorem lift_swap (b : ℝ) (F : Field) (w : Word) (i j : Dir) :
    lift b F (i::j::w) = lift b F (j::i::w) := by
  funext z
  simp only [lift,jet_swap bandR.kernel i j,degree_cons,add_left_comm (cost i) (cost j)]

variable {U V : Tower}

theorem match_jet (u : Coherent U) (v : Coherent V)
    (h : ∀ z : Y, z.1 < T → 0 < radius 0 z → U [] z = V [] z)
    (w : Word) (z : Y) (a : z.1 < T) (q : 0 < radius 0 z) : U w z = V w z := by
  induction w generalizing z with
  | nil => exact h _ a q
  | cons i w ih =>
    have e : Tendsto (line z (dir i)) (𝓝 0) (𝓝 z) := by
      simpa using (line_diff z (dir i) 0).continuousAt.tendsto
    refine (u i w z).unique ((v i w z).congr_of_eventuallyEq ?_)
    filter_upwards [e.eventually (continuousAt_fst.eventually (gt_mem_nhds a)),
      e.eventually ((radius_cont 0).continuousAt.eventually (lt_mem_nhds q))] with t d c
    exact ih _ d c

end Ricci5.Outer
