import Ricci5.KummerKatoError

/-! # A compactly supported current measuring tilt out of the exceptional direction -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

def flow (H : FrameJet.Field) (ε : ℝ) (n : ℕ) :=
  wronskian (radial (probe n)) (value H ε) (axial (raised (probeD n))) (velocity H ε)

theorem flow_off (H : FrameJet.Field) (ε : ℝ) (h : 2*unit n < x 0) : flow H ε n x = 0 := by
  simp [flow,wronskian,times,radial,axial,raised,(probe_off h).1,(probe_off h).2]

theorem Static.flow_diff (b : Static H C) (p : 0 < ε) (n : ℕ) (y : EulerShell)
    (m : y ∈ regularBox 1) : VD (flow H ε n) (coords y) := by
  have h := b.normal.some.tensor.c2 m
  have q : 1 < coords y 0 := m.1
  have z := zero_lt_one.trans q
  intro i
  exact (times_diff (radial_diff (dp n z)) (velocity_diff (coords_chart m) h p) i).sub
    (times_diff (value_diff (FD_of_C2 h) p) (axial_diff (raised_derivative q (ddp n z))) i)

theorem Static.flow_bound (b : Static H C) (p : 0 < ε) (n : ℕ) (m : y ∈ regularBox 1) :
    probe n y.1 * (48/y.1^6 * gap (H (coords y)) / value H ε (coords y)^3) ≤
      divergence 1 (flow H ε n) (coords y) + value H ε (coords y)*err n y.1 := by
  have h := b.normal.some.tensor.c2 m
  have q : 1 < coords y 0 := m.1
  have z := zero_lt_one.trans q
  have d := ddp n z
  rw [flow,green (radial_diff (dp n z)) (value_diff (FD_of_C2 h) p)
    (axial_diff (raised_derivative q d)) (velocity_diff (coords_chart m) h p)
    (radial_gradient (coords_chart m) (dp n z)) (value_grad (FD_of_C2 h) p),
    radial_div (coords_chart m) d,Kato.radial,show coords y 0 = y.1 from rfl,err]
  have j : 0 ≤ probe n y.1 := mul_nonneg (cutoff_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (b.lower m p) j).trans_eq (by ring)

end Ricci5.Kato
