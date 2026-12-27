import Ricci5.KummerSchauderEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Every matrix in the rescaled equation is positive definite in a
neighbourhood of each point of its closed ball and has C² entries there. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
namespace Physical.CutMetric.SchauderPatch

theorem valid.regular {A : SchauderPatch} {P : BackgroundScale} {δ : ℝ} {y : Resolved}
    (h : A.valid P y δ) {x : R} (hx : x ∈ closedBall A.center δ) :
    LocalMetric.RegularAt (A.metric P) x := by
  have inside := h.2.2 hx
  cases A with
  | cap b i z =>
    have germ := CapBlowup.background_germ P (x:=x) inside.2
    have reg := gram_regular one_pos x
    rw [metric]
    constructor
    · filter_upwards [germ,reg.positive] with t ht hp
      exact ht.symm ▸ hp
    · intro j k
      exact (reg.smooth j k).congr_of_eventuallyEq
        (germ.mono fun _ ht => congrArg (fun M : Mat => M j k) ht)
  | cone b i r z =>
    have pos : 0 < r := h.1.1.1
    have ne : x ≠ 0 := by
      have hn : lead i (coord.symm x) ≠ 0 := inside.1
      rintro rfl
      cases i <;> simp [lead] at hn
    have reg := regular_annulus P (smul_ne_zero pos.ne' ne) inside.2
    have smooth : ContDiffAt ℝ 2 (fun t : R => r • t) x :=
      (contDiffAt_const (c:=r)).smul (contDiffAt_id (x:=x))
    have form : Dilation.metric 0 r (annulus P) = (fun t => annulus P (r • t)) := by
      funext t
      rw [Dilation.metric,Dilation.coord,zero_add]
    rw [metric,form]
    exact ⟨smooth.continuousAt.eventually reg.positive,
      fun j k => (reg.smooth j k).comp x smooth⟩
  | flat p => exact regular_flat x

end Physical.CutMetric.SchauderPatch
end Ricci5.Kummer.Concentration
