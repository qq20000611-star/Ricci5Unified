import Ricci5.KummerAveragingProfile

/-! # Exact homogeneity and regularity of the radial Green error -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open VolumeRead (price)
open ALE (rad amp Spin)
variable {a b w s : ℝ} {q : EulerShell} {A B R g₀ : ℕ → ℝ}
    {o : ℕ → EulerShell} {K : Transverse.Kernel}

variable {f₀ : ℕ → Field} {Q : ℕ → Y → Space4 → Mat4} {g d : ℕ → ℝ}

open Tracking (Track)
open VolumeRead (opening Profile)
variable {c l₀ : ℝ}

open EguchiHanson.AngularForms.RadialTest Kummer.Radial
open ExactCut (flux)
variable {R₀ : ℝ}

theorem error_scale (h : 0 < s) (b R₀ r : ℝ) :
    errorFactor (b/s) (R₀/s) (r/s) = s^2 * errorFactor b R₀ r := by
  simp only [errorFactor,cutDD,cutD,div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

theorem flux_scale (h : 0 < a) (b R₀ r : ℝ) :
    flux (b/Real.sqrt a) (R₀/Real.sqrt a) (r/Real.sqrt a) = a * flux b R₀ r := by
  have k := Real.sqrt_pos.mpr h
  rw [ExactCut.flux,←mul_div_assoc,←mul_div_assoc,error_scale k,error_scale k,error_scale k,
    Real.sq_sqrt h.le,ExactCut.flux,ExactCut.blend,ExactCut.blend]
  ring

theorem error_smooth {V : ℝ × ℝ × ℝ → ℝ} (d : ContDiffAt ℝ 1 V (0,1,r))
    (k : 0 < V (0,1,r)) (m : 0 < r) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℝ => errorFactor x.1 (V x) x.2.2) (0,1,r) := by
  have u : ContDiff ℝ 3 cutoff := cutoff_smooth.of_le (by simp)
  have q : ContDiff ℝ 2 (deriv cutoff) := ContDiff.deriv' (by convert u using 1; norm_num)
  have j : ContDiff ℝ 1 (deriv (deriv cutoff)) := ContDiff.deriv' (by convert q using 1; norm_num)
  have b : ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℝ => x.2.2) (0,1,r) := by fun_prop
  have t := ((contDiffAt_const (c:=2)).mul b).div d k.ne'
  have s := (q.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).contDiffAt.comp _ t
  have v := j.contDiffAt.comp _ t
  have a := contDiffAt_fst.div b m.ne'
  have o := (contDiffAt_const (c:=2)).div d k.ne'
  exact ((contDiffAt_const.sub (a.pow 4)).mul (v.mul (o.pow 2))).add
    ((((contDiffAt_const.mul (a.pow 4)).sub contDiffAt_const).mul (s.mul o)).div b m.ne')

end Ricci5.Averaging
