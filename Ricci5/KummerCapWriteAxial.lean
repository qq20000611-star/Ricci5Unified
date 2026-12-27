import Ricci5.KummerCapWriteMixed

/-! # The compact three-mode family as an actual symmetric bilinear tensor -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

def scaleMode (b : ℝ) (p : C2) : Form C2 :=
  Mark.bil ⟨LinearMap.fst ℂ ℂ ℂ,verticalLinear p,
    momentum b p/(weight p.1)^2,-(1/(4*momentum b p))⟩

def modes (d : Bool) (b : ℝ) (u : Spin) (p : C2) : Form C2 :=
  variationRate b p • (mixed d u p + u 2 • scaleMode b p)

def emission (a : ℝ) (u : Spin) (d : Bool) (p : C2) :=
  ALE.coreCut a (Real.sqrt (momentum (a^2) p)) • modes d (a^2) u p

theorem modes_symm (d : Bool) (b : ℝ) (u : Spin) (p : C2) : Mark.Symm (modes d b u p) := by
  intro i j
  simp only [modes,smul_apply,add_apply,mixed_symm d u p i j,
    scaleMode,Mark.bil_symm _ i j]

theorem symmetric (a : ℝ) (u : Spin) (d : Bool) (p : C2) : Mark.Symm (emission a u d p) := by
  intro i j
  simp only [emission,smul_apply,modes_symm d (a^2) u p i j]

theorem mode_diag (d : Bool) (b : ℝ) (u : Spin) (p j : C2) :
    modes d b u p j j = ALE.fibreMode d b u p j := by
  have e : scaleMode b p j j = momentum b p/(weight p.1)^2 * Complex.normSq j.1 -
      1/(4*momentum b p)*Complex.normSq (vertical p j) := by
    rw [scaleMode,Mark.bil_diag,sub_eq_add_neg,←neg_mul]
    rfl
  simp only [modes,smul_apply,add_apply,smul_eq_mul,
    mixed_diag,e,ALE.fibreMode,variation]
  ring

theorem diag (a : ℝ) (u : Spin) (d : Bool) (p j : C2) :
    emission a u d p j j = ALE.compactMode d a u p j := by
  simp only [emission,smul_apply,smul_eq_mul,mode_diag,ALE.compactMode]

end Ricci5.CapWrite
