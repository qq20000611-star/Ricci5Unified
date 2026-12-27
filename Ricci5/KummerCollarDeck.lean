import Ricci5.KummerCollarSurface

/-! # Antipodal descent of the two-parameter marking -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

theorem leaf_neg (h : Band n) (v : Spin) (x : C2) : leaf v n (-x) = leaf v n x := by
  apply (leaf_symm _ _ _).ext (leaf_symm _ _ _)
  intro j
  suffices e : leaf v n (-x) (-j) (-j) = leaf v n x j j by
    simpa only [map_neg,neg_apply,neg_neg] using e
  rw [leaf_diag,leaf_diag,back_neg,
    odd_derivative (back_neg n) (h.back_smooth.differentiable (by simp))]
  simp [ALE.uncutEnergy,flatEnergy,mass_neg,CanonicalForm.area,radialLinear]

omit [FlatShape] in
theorem shift_neg (h : Band n) (v : Spin) (D : Spin →L[ℝ] Spin) (x : C2) :
    shift v n D (-x) = -shift v n D x := by
  apply ContinuousLinearMap.ext
  intro w
  change horizontalField v n D w (-x) = -horizontalField v n D w x
  rw [horizontalField,horizontalField,back_neg,arm_neg,cover_neg,
    odd_derivative (go_neg n) (h.go_smooth.differentiable (by simp)),neg_sub_neg,neg_sub]

end Ricci5.Collar
