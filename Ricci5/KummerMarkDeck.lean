import Ricci5.KummerMarkMatch

/-! # Descent of metric, parameter velocities and horizontal vectors under inversion -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

theorem odd_derivative {f : C2 → C2} (o : ∀ x, f (-x) = -f x)
    (d : Differentiable ℝ f) (x j : C2) : fderiv ℝ f (-x) (-j) = -fderiv ℝ f x j := by
  have n : HasFDerivAt (fun y : C2 => -y) (-(ContinuousLinearMap.id ℝ C2)) x := (hasFDerivAt_id x).neg
  have k := (d (-x)).hasFDerivAt.comp x n
  rw [show f ∘ (fun y : C2 => -y) = -f from funext o] at k
  exact DFunLike.congr_fun (k.unique (d x).hasFDerivAt.neg) j

theorem go_neg (v : Spin) (x : C2) : go v (-x) = -go v x := by simp [go,Forms.twist,turn_odd]
theorem back_neg (v : Spin) (x : C2) : back v (-x) = -back v x := by simp [back,Forms.twist,turn_odd]
theorem arm_neg (v w : Spin) (x : C2) : arm v w (-x) = -arm v w x := by
  unfold arm
  rw [show (fun p => go p (-x)) = -(fun p => go p x) from funext fun p => go_neg p x,
    fderiv_neg,neg_apply]

theorem mass_neg (x : C2) : flatNorm (-x) = flatNorm x := by simp [flatNorm]

theorem cover_neg (b : ℝ) (u : Spin) (x : C2) :
    ALE.coverShift b u (-x) = -ALE.coverShift b u x := by
  simp [ALE.coverShift,mass_neg,ALE.coverVector]
  constructor <;> ring

namespace Band
variable (h : Band v)
include h

theorem generator_neg (w : Spin) (x : C2) : generator v w (-x) = -generator v w x := by
  rw [generator,generator,back_neg,arm_neg,cover_neg,
    odd_derivative (go_neg v) (h.go_smooth.differentiable (by simp)),neg_sub_neg,neg_sub]

theorem length_neg (x j : C2) : length v (-x) (-j) = length v x j := by
  rw [length,length,back_neg,odd_derivative (back_neg v) (h.back_smooth.differentiable (by simp))]
  simp [ALE.uncutEnergy,flatEnergy,mass_neg,CanonicalForm.area,radialLinear]

variable [FlatShape]

theorem marked_neg (x : C2) : marked v (-x) = marked v x := by
  apply (marked_symm _ _).ext (marked_symm _ _)
  intro j
  have k := h.length_neg x j
  simpa only [←marked_diag,map_neg,neg_apply,neg_neg] using k

end Band

end Ricci5.Mark
