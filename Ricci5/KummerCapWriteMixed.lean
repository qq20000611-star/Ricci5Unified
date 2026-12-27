import Ricci5.KummerCapWriteMass
import Ricci5.KummerALEModeSmooth

/-! # Polarization of the two transverse rotation modes -/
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

open ContinuousLinearMap

def cross (d : Bool) (p : C2) : C2 →L[ℝ] C2 →L[ℝ] ℂ :=
  let L := ((verticalLinear p).restrictScalars ℝ).toContinuousLinearMap
  let B := (weight p.1:ℂ)⁻¹ • (mul ℝ ℂ).bilinearComp (fst ℝ ℂ ℂ) L
  if d then B else -B

theorem cross_value (d : Bool) (p j : C2) : cross d p j j = orientedAngular d p j := by
  have e : (weight p.1:ℂ)⁻¹ * (j.1*vertical p j) = angularPair p j := by
    rw [angularPair,div_eq_inv_mul]
  cases d
  · exact congrArg Neg.neg e
  · exact e

def mixed (d : Bool) (u : Spin) (p : C2) : Form C2 :=
  let m := u 0 • Complex.imCLM + u 1 • Complex.reCLM
  let F : Form C2 := (m.postcomp C2).comp (cross d p)
  (2:ℝ)⁻¹ • (F+F.flip)

theorem mixed_symm (d : Bool) (u : Spin) (p : C2) : Mark.Symm (mixed d u p) := by
  intro i j
  simp only [mixed,smul_apply,add_apply,flip_apply,add_comm]

theorem mixed_diag (d : Bool) (u : Spin) (p j : C2) :
    mixed d u p j j = u 0*(orientedAngular d p j).im + u 1*(orientedAngular d p j).re := by
  let m := u 0 • Complex.imCLM + u 1 • Complex.reCLM
  change (2:ℝ)⁻¹ * (m (cross d p j j) + m (cross d p j j)) = m (orientedAngular d p j)
  rw [cross_value]
  ring

end Ricci5.CapWrite
