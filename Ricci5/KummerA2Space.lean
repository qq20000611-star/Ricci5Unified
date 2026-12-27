import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The five-dimensional Euclidean lift and parabolic dilations -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

abbrev Ix := Fin 5
abbrev E := EuclideanSpace ℝ Ix
abbrev Y := ℝ × E
abbrev Field := Y → ℝ
abbrev Dir := Option Ix
abbrev Word := List Dir

def e (i : Ix) : E := EuclideanSpace.single i 1
def dir : Dir → Y
  | none => (1,0)
  | some i => (0,e i)

def cost : Dir → ℕ
  | none => 2
  | some _ => 1

def degree : Word → ℕ
  | [] => 0
  | i::w => cost i + degree w

@[simp] theorem degree_nil : degree [] = 0 := rfl
@[simp] theorem degree_cons (i w) : degree (i::w) = cost i + degree w := rfl
@[simp] theorem degree_append (w v : Word) : degree (w++v) = degree w + degree v := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih,add_assoc]

def line (p v : Y) (s : ℝ) := p + s • v
def δ (b : ℝ) (p : Y) : Y := (b^2 * p.1,b • p.2)

@[simp] theorem norm_e (i : Ix) : ‖e i‖ = 1 := by simp [e]
@[simp] theorem norm_dir (i : Dir) : ‖dir i‖ = 1 := by cases i <;> simp [dir,Prod.norm_def]
@[simp] theorem line_zero (p v : Y) : line p v 0 = p := by simp [line]
@[simp] theorem δ_add (b : ℝ) (p q : Y) : δ b (p+q) = δ b p + δ b q := by
  simp [δ,mul_add,smul_add,Prod.mk_add_mk]
@[simp] theorem δ_smul (b c : ℝ) (p : Y) : δ b (c • p) = c • δ b p := by
  simp [δ,smul_comm b c,mul_left_comm]
theorem δ_comp (b c : ℝ) (p : Y) : δ b (δ c p) = δ (b*c) p := by
  simp [δ,mul_pow,mul_smul,mul_assoc]
theorem δ_dir (b : ℝ) (i : Dir) : δ b (dir i) = b^cost i • dir i := by
  cases i <;> simp [δ,cost,dir]
@[fun_prop] theorem continuous_δ (b : ℝ) : Continuous (δ b) := by unfold δ; fun_prop

end Ricci5.Kummer.AxisHeat
