import Ricci5.KummerA1GaugeRemainder

/-! # Quadratic tangential and linear normal bounds for the time gauge -/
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


theorem RegularChart.normal_gauge (h : RegularChart S T R L a G Z A φ) (p : Fraction a)
    (i : N) : Loc1 (cyl S T L) a 1 (gauge φ i.succ) :=
  Vanish.first (fun _ e => (h.gauge_jet p).normal _ e i) p (h.reg_gauge p _)

theorem Flat.transport (h : Flat (cyl S T L) F) (p : Fraction a) (f : Extra (cyl S T L) a F)
    (t : Loc1 (cyl S T L) a 0 (W 0))
    (u : ∀ i : N, Loc1 (cyl S T L) a 1 (W i.succ)) : Loc1 (cyl S T L) a 2 (transport F W) := by
  apply ((h.tangent f.reg.smooth (Or.inr rfl)).second p f.dt).sub
  apply loc_sum (A:=fun i => X i F * W i)
  intro i
  cases i using Fin.cases with
  | zero =>
    have d := (h.tangent f.reg.smooth (Or.inl rfl)).second p (f.reg.dx 0)
    simpa only [add_zero] using d.mul p t
  | succ i =>
    have d := (h.grad i.succ).first p (f.reg.dx _)
    rw [show (2:ℝ)=1+1 by norm_num]
    exact d.mul p (u i)

theorem RegularChart.axial_gauge (h : RegularChart S T R L a G Z A φ) (p : Fraction a) :
    Loc1 (cyl S T L) a 2 (gauge φ 0 - w₀ Z) := by
  have n := h.toSeed.correction_flat.transport p h.jet.correction
    ((h.reg_gauge p 0).scale p) (h.normal_gauge p)
  have v := ((h.axes.regX p).inv h.axes.posX.away).scale p
  have m := n.mul p v
  rw [add_zero] at m
  exact m.congr (h.toSeed.gauge_remainder h.velocity).symm

end Ricci5.Kummer.AxisChart
