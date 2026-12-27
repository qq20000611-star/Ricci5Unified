import Ricci5.KummerA2BandDiff

/-! # Every derivative of a lag-localized Gaussian has all finite moments -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

inductive Band : Field → Prop
  | base {a : ℝ → ℝ} {p : E → ℝ} : Lag a → Poly p → Band (term a p)
  | add {f g : Field} : Band f → Band g → Band (fun z => f z + g z)

namespace Band
variable {f : Field} (h : Band f)
include h

theorem smooth : ContDiff ℝ ∞ f := by
  induction h with
  | base a p => exact smooth_term a p
  | add _ _ x y => exact x.add y

theorem rapid : Rapid f := by
  induction h with
  | base a p => exact term_rapid a p
  | add _ _ x y => exact x.add y

theorem supported (z : Y) (p : z.1 ∉ window) : f z = 0 := by
  induction h with
  | base a _ => simp [term,a.outside _ p]
  | add _ _ x y => simp [x,y]

theorem diff (i : Dir) : Band (pd i f) := by
  induction h with
  | base a p =>
    cases i with
    | none =>
      rw [pd_time a p]
      exact (base a.derivative p).add (base a.lag (Poly.sq.mul p))
    | some j =>
      obtain ⟨q,hq,d⟩ := p.derivative (e j)
      rw [pd_space a p j d]
      exact (base a hq).add (base a.axis ((Poly.form _).mul p))
  | @add f g u v a b =>
    have e : pd i (fun z => f z + g z) = fun z => pd i f z + pd i g z := by
      funext z
      apply pd_eq (u.smooth.add v.smooth)
      simpa only [line_zero] using! (pd_diff u.smooth i z 0).add (pd_diff v.smooth i z 0)
    rw [e]
    exact a.add b

theorem all (w : Word) : Band (jet f w) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.diff i

theorem kernel : Kernel f := ⟨h.smooth,fun w => (h.all w).rapid⟩
end Band

end Ricci5.Kummer.AxisHeat
