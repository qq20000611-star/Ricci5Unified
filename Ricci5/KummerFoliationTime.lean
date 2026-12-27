import Ricci5.KummerFoliationNormal

/-! # Time block of the actual five-dimensional shifted operator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

namespace Good
variable (h : Good B V p)
include h

theorem time (m : ℝ) (U : Spin) (i j : Fin 4) :
    Shift.timeHH (fibreTime (B p.1) m p.2) (ALE.beta (B p.1) U p.2)
      (timeD (B p.1) U p.2) (bundleJet (base B) p) (unit i) (unit j) =
    ALE.TT (B p.1) (ALE.velocity (B p.1) m U) p.2 i j := by
  let D := lineAt (B p.1) m
  let Z := fun _ : ℝ => U
  let q₀ := ((0:ℝ),p.2)
  have l : Good D Z q₀ := time_line h.size h.place m U
  have u := l.strain.trans (ALE.strain_eq (line_has (B p.1) m) l.size h.place Z)
  have e : D q₀.1 = B p.1 := line_zero _ _
  rw [line_zero] at u
  refine Eq.trans ?_ (congrArg (fun A : Mat4 => A i j) u)
  change _ = move (base D) (motion D Z) q₀ (unit i) (unit j)
  have i₁ := h.metric.differentiableAt (by norm_num)
  have i₂ := l.metric.differentiableAt (by norm_num)
  have s : leaf (base D) q₀.1 = leaf (base B) p.1 := by
    funext z; simp only [leaf,base,e]
  have w : motion D Z q₀ = ALE.beta (B p.1) U p.2 := by simp only [motion,e]; rfl
  have r : base D q₀ = base B p := by simp only [base,e]; rfl
  rw [Shift.timeHH,formula i₂,vertical_d i₁,vertical,vertical,w,←along i₁,←along i₂,s,r,
    time_column h.size h.place m,time_column h.size h.place m]
  rfl

end Good

end Ricci5.Foliation
