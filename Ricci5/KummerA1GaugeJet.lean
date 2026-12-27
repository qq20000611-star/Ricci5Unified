import Ricci5.KummerA1GaugeEquation

/-! # The intrinsic first normal coefficient of the time gauge -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


theorem FirstJet.gauge_jet (h : FirstJet (cyl S T L) Z A φ) (m : smoothMap (cyl S T L) φ)
    (v : Velocity (cyl S T L) φ W) (w : ∀ i, Smooth (cyl S T L) (W i))
    (p : ∀ z ∈ cyl S T L, X 0 Z z ≠ 0)
    (q : ∀ z ∈ cyl S T L, (mat A z)⁻¹ * mat A z = 1) :
    GaugeJet (cyl S T L) Z A W := by
  refine ⟨fun _ e => h.velocity_z m v e (p _ e),fun _ e => h.velocity_n m v e (q _ e),?_⟩
  intro z e i j
  let B := Matrix.of fun i j : N => X j.succ (W i.succ) (axis z)
  have r : mat A z * B = mat (normalDrift Z A) z :=
    Matrix.ext fun i j => h.velocity_dx m v w e (p _ e) (q _ e) i j
  have b : mat (W₁ Z A) z = B := by
    rw [W₁,mat_mm,mat_mi,←r,←Matrix.mul_assoc,q z e,Matrix.one_mul]
  exact congrArg (fun t => t i j) b.symm

theorem Ortho.frame_left {ι : Type} [Fintype ι] [DecidableEq ι] {G A : MF ι}
    (h : Ortho D G A) (e : z ∈ D) : (mat A z)⁻¹ * mat A z = 1 := by
  rw [ortho_inv (h z e),h z e]

theorem RegularChart.gauge_jet (h : RegularChart S T R L a G Z A φ) (p : Fraction a) :
    GaugeJet (cyl S T L) Z A (gauge φ) :=
  h.jet.toFirstJet.gauge_jet h.jet.map h.velocity (fun i => (h.reg_gauge p i).smooth)
    (fun _ e => (h.axes.posX.pos e).ne') (fun _ e => h.axes.orth.frame_left e)

theorem Axes.invA (h : Axes S T R L a G Z A) (p : Fraction a) :
    RM (cyl S T L) a 2 (mi A) := by
  have r := (h.ambient.toMetricData.normal_metric p h.arc).reg.lower (by decide : 2 ≤ 3)
  exact (h.regular.tr.mul r).congr (fun _ e => (ortho_inv (h.orth _ e)).symm)

theorem Axes.drift_reg (h : Axes S T R L a G Z A) (p : Fraction a) :
    Reg (cyl S T L) a 1 (w₀ Z) :=
  h.arc.drift h.ambient.toMetricData.density_reg p

theorem Axes.first_reg (h : Axes S T R L a G Z A) (p : Fraction a) :
    RM (cyl S T L) a 0 (W₁ Z A) := by
  have b : RM (cyl S T L) a 0 (normalDrift Z A) := fun i j =>
    (h.regular i j).dt.sub (((h.slope i j).lower (Nat.zero_le _)).mul
      ((h.drift_reg p).lower (Nat.zero_le _)))
  exact ((h.invA p).lower (Nat.zero_le _)).mul b

end Ricci5.Kummer.AxisChart
