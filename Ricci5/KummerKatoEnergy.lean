import Ricci5.KummerKatoMass

/-! # Caccioppoli estimates at the inverse-linear decay threshold -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

structure Static (H : FrameJet.Field) (C : ℝ) : Prop where
  normal : Nonempty (NormalTensor 1 H)
  left : LeftOn 1 H
  equation : ∀ y ∈ regularBox 1, tensorLichnerowicz 1 H (coords y) = 0
  constant : 0 ≤ C
  decay : ∀ y ∈ regularBox 1, sizeSq H (coords y) ≤ C / y.1 ^ 2

def energy (H : FrameJet.Field) := derivativePair 1 H H
def work (H : FrameJet.Field) := selfCut 1 H
def radialCost (H : FrameJet.Field) (n : ℕ) (y : EulerShell) :=
  exhaustSlope n y ^ 2 * radialSq 1 H y

theorem energy_nn (H : FrameJet.Field) (y : EulerShell) : 0 ≤ energy H y := by
  unfold energy derivativePair dotProduct
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem energy_eq (H : FrameJet.Field) (y : EulerShell) :
    energy H y = ∑ j, (delta 1 H (coords y) j)^2 := by
  simp only [energy,derivativePair,dotProduct,sq]

theorem Static.energy_meas (p : Static H C) : AEStronglyMeasurable (energy H) μ := by
  obtain ⟨q⟩ := p.normal
  have h : ContinuousOn (energy H) (regularBox 1) := by
    intro y m
    have v (j : Fin 4) : ContinuousAt (fun y => delta 1 H (coords y) j) y :=
      (delta_diff one_pos (coords_chart m) (q.tensor.c2 m) j).continuousAt.comp coords_cont.continuousAt
    apply ContinuousAt.continuousWithinAt
    rw [funext (energy_eq H)]
    exact tendsto_finsetSum (f:=fun j u => (delta 1 H (coords u) j)^2)
      (a:=fun j => (delta 1 H (coords y) j)^2) _ fun i _ => ((v i).pow 2).tendsto
  rw [μ,box_eq one_pos]
  exact (h.aestronglyMeasurable (μ:=volume) (open_box _).measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem Static.work_int (p : Static H C) (n : ℕ) : Integrable (work H n) μ :=
  selfCut_mem one_pos p.normal.some p.left _

theorem Static.work_zero (p : Static H C) (n : ℕ) : (∫ y, work H n y ∂μ) = 0 :=
  mixed_cut_zero one_pos p.normal.some p.normal.some p.left p.left n

theorem Static.work_value (p : Static H C) (m : y ∈ regularBox 1) (n : ℕ) :
    work H n y = 4*exhaust n y^2 * energy H y +
      8*exhaust n y*exhaustSlope n y * boundaryPair 1 H H y := by
  simp only [work,selfCut,cutoffPair,operatorPair,p.equation y m,energy,
    show ∀ A, contract A 0 = 0 from fun _ => by simp [contract,colDot]]
  ring

end Ricci5.Kato
