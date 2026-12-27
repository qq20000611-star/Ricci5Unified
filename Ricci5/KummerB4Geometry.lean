import Ricci5.KummerB4Collar

/-! # Geometry hypotheses for the comparison on a family of physical boxes -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace Collar
variable {z : Collar I X}
variable (z : Collar I X)

/-- e and w measure the scaled axis drift and the smaller gauge remainder.
    D measures the space discrepancy including the shift. -/
structure Geometry (d : Grid I) (m D e w : I → ℝ) : Prop where
  ratio : Small z.l
  scaled : z.family.Bounds d m
  shear : ∀ i, (z.l*m) i ≤ D i
  regular : Nearby d D z.family.g
    (fun i => Jet.const (block (z.family.k i) (z.η i)))
  valid : ∀ i, (z.actual i).Valid
  validFlat : ∀ i, (z.regular i).Valid
  elliptic : ∃ c : ℝ, 0 < c ∧
    (∀ i, Elliptic c (z.actual i).metric.val) ∧
    (∀ i, Elliptic c (z.regular i).metric.val)
  time : H d 1 z.kt
  axisSpeed : H d e z.u
  deriv : H d e z.du
  gauge : H d w z.rest
  speed : Small e
  small : Small w

variable {z} {D e w : I → ℝ}
namespace Geometry
variable (h : z.Geometry d m D e w)
include h

theorem metric : Nearby d D (fun i => (z.actual i).metric) (fun i => (z.regular i).metric) :=
  SliceData.against_constant h.ratio h.regular

theorem inv : H d 1 (fun i => (z.actual i).sharp) := by
  obtain ⟨c,hc,t,_⟩ := h.elliptic
  exact h.metric.left.fst.elliptic (fun i => (h.valid i).metric.dualAt) hc t

theorem invFlat : H d 1 (fun i => (z.regular i).sharp) := by
  obtain ⟨c,hc,_,t⟩ := h.elliptic
  exact h.metric.right.fst.elliptic (fun i => (h.validFlat i).metric.dualAt) hc t

theorem axisGauge : H d e z.axisGauge := by
  have t : H d e (fun i => z.u i • (axis : Space X)) := by
    simpa only [mul_one] using h.axisSpeed.smul (H.const d (axis : Space X))
  have r : H d e (fun i => Shift.axisD (X:=X) (z.du i)) := by
    have p := h.deriv.smul (H.const d (Shift.axisD (X:=X) 1))
    rw [mul_one] at p
    refine p.congr fun i => ?_
    apply ContinuousLinearMap.ext; intro x
    simp [Shift.axisD,smul_comm (z.du i) (q x)]
  exact t.pair r

theorem gauge_bound : H d 1 z.gauge :=
  (h.axisGauge.bounded h.speed.le).add (h.gauge.bounded h.small.le)
end Geometry

end Collar

end Ricci5.Kummer.Residual
