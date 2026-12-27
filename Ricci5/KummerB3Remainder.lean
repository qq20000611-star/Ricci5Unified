import Ricci5.KummerB3Horizontal

/-! # Error bound before pairing with the period tensor -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

variable {Ω : Type*} {p : ScaleDomain Ω} {u : Ω → Point}
namespace Data
variable (h : Data p u)
include h

theorem total : FieldBound p p.H (fun x => (u x).h) := h.regular.total h.core

theorem regular_heat (i j : I) :
    Est p 2 p.R (fun x => heat (u x).m (u x).a (u x).reg i j) :=
  ((h.regular.time i j).sub (h.background.c.left (h.regular.axial i.succ j.succ))).sub
    ((h.gauge.drift.left (h.regular.first 0 i.succ j.succ)).raise (by decide))

theorem advect (i j : I) :
    Est p 2 p.rem (fun x => Tensor.advect (u x).h (u x).a i j) := by
  unfold Tensor.advect
  apply Est.finite
  intro k
  exact ((h.gauge.vertical k).mono p.R_H).mul_le (h.total.first k.succ i.succ j.succ) p.HH

theorem lie (i j : I) :
    Est p 2 p.rem (fun x => Tensor.lie (vertical (u x).h.h) (u x).a.dY i j) := by
  unfold Tensor.lie
  apply Est.finite
  intro k
  have C (r s) := (h.gauge.derivative r s).mono p.R_H
  exact ((h.total.value k.succ j.succ).mul_le (C i k) p.HH).add
    ((h.total.value i.succ k.succ).mul_le (C j k) p.HH)

theorem drift_error (i j : I) : Est p 2 p.rem (fun x => (u x).driftError i j) := by
  have hn := h.gauge.normal.mono p.R_H
  have hy (i) := (h.gauge.covector i).mono p.R_H
  have a := (hn.mul_le (h.background.speed i j) p.HM).raise (by decide : 0+1 ≤ 2)
  have b := (hn.mul_le (h.total.first 0 i.succ j.succ) p.HH).raise (by decide : 0+1 ≤ 2)
  have c := ((hy i).mul_le (h.total.value 0 j.succ) p.HH).raise (by decide : 1+0 ≤ 2)
  have d := ((hy j).mul_le (h.total.value i.succ 0) p.HH).raise (by decide : 1+0 ≤ 2)
  exact ((((a.add b).add c).add d).add (h.advect i j)).add (h.lie i j)

theorem errors (sm : Small (fun x => (u x).m) (fun x => (u x).h))
    (un : ∀ x, p.H x ≤ 1) (i j : I) :
    Est p 2 p.allTerms (fun x => (u x).error i j) :=
  (((nonlinear_est h.background h.total sm un (d := fun x => (u x).d)
      (fun x => (u x).inverse) i j).sub (h.drift_error i j)).mono p.rem_all).add
    ((h.regular_heat i j).mono p.R_all)

theorem threshold :
    ∃ ε > 0, (∀ x, p.H x ≤ ε) →
      (∀ i j, Est p 2 p.allTerms (fun x => (u x).error i j)) := by
  obtain ⟨ε,he,low⟩ := small_of_H h.background h.total
  exact ⟨min 1 ε,lt_min zero_lt_one he,fun b =>
    h.errors (low fun x => (le_min_iff.mp (b x)).2) (fun x => (le_min_iff.mp (b x)).1)⟩

end Data
end Ricci5.Kummer.Projection.Tensor
