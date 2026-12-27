import Ricci5.KummerMarkJoint

/-! # Smoothness of the angular velocity, transverse rotation and cut-off orbit -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {n : WithTop ℕ∞}

theorem spin_smooth (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ g p₀) :
    ContDiffAt ℝ ∞ (fun p => spin (f p) (g p)) p₀ := by
  have k := lift_smoothAt h.1
  have l := k.comp _ a
  have m := (k.fderiv_right (m:=∞) (by simp)).comp _ a
  exact (contDiffAt_const (c:=(2:ℝ))).smul (ALE.axes.contDiff.contDiffAt.comp _
    ((ALE.conjugate.contDiff.contDiffAt.comp _ l).mul (m.clm_apply d)))

theorem orbit_smooth (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun p => ALE.orbit (f p) (A p)) p₀ := by
  simp_rw [fun u y => quat.eq_symm_apply.mpr (ALE.orbit_quaternion u y)]
  exact quat.symm.contDiff.contDiffAt.comp _ ((contDiffAt_const (c:=(1/2:ℝ))).smul
    ((ALE.body.contDiff.contDiffAt.comp _ a).mul (quat.contDiff.contDiffAt.comp _ d)))

variable [FlatShape]

theorem rad_smooth (h : 0 < c p₀) (a : ContDiffAt ℝ ∞ c p₀)
    (d : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun p => ALE.rad (c p) (flatNorm (A p))) p₀ := by
  have k : ContDiffAt ℝ ∞ (fun p => flatNorm (A p)) p₀ := by unfold flatNorm; fun_prop
  have i := add_pos_of_nonneg_of_pos (sq_nonneg (flatNorm (A p₀))) (sq_pos_of_pos h)
  exact (((k.pow 2).add (a.pow 2)).sqrt i.ne').sqrt (Real.sqrt_pos.mpr i).ne'

theorem cover_smooth (h : 0 < c p₀) (a : ContDiffAt ℝ ∞ c p₀)
    (d : ContDiffAt ℝ ∞ A p₀) (b : ContDiffAt ℝ ∞ g p₀) :
    ContDiffAt ℝ ∞ (fun p => ALE.coverShift (c p) (g p) (A p)) p₀ := by
  have k : ContDiffAt ℝ ∞ (fun p => flatNorm (A p)) p₀ := by unfold flatNorm; fun_prop
  have e : ∀ t u y, ALE.coverShift t u y = ALE.orbit u y - ALE.tiltError t u y := by
    intro t u y
    rw [←ALE.shift_error,sub_sub_cancel]
  simp_rw [e]
  exact (orbit_smooth b d).sub ((contDiffAt_const.sub
    (k.div ((rad_smooth h a d).pow 2) (pow_ne_zero _ (ALE.rad_pos h _).ne'))).smul
      (orbit_smooth (ALE.planar_smooth.contDiffAt.comp _ b) d))

end Ricci5.Mark
