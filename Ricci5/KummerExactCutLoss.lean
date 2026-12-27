import Ricci5.KummerExactCutMask

/-! # Radial dilation law for the tail discarded by each cutoff -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.ExactCut

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

def lost (R : ℝ) (f : ℝ → ℝ) (r : ℝ) := (1 - cut R r)*f r

theorem support (h : 0 < R) (q : a ≤ R/2) (f : ℝ → ℝ) :
    (∫ r in Ioi a, lost R f r) = ∫ r, lost R f r := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r m
  rw [lost,cut_full h ((not_lt.mp m).trans q),sub_self,zero_mul]

theorem doubled {f : ℝ → ℝ} (h : 0 < R) (q : a ≤ R/2)
    (d : ∀ r, f (2*r) = D/2 * f r) :
    (∫ r in Ioi a, lost (2*R) f r) = D * ∫ r in Ioi a, lost R f r := by
  have e : (fun r => lost (2*R) f (2*r)) = fun r => D/2 * lost R f r := by
    funext r
    rw [lost,lost,d,cut,cut,show 2*(2*r)/(2*R) = 2*r/R by field_simp]
    ring
  have k := Measure.integral_comp_mul_left (lost (2*R) f) 2
  rw [e,integral_const_mul,smul_eq_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)] at k
  rw [support (by positivity : 0 < 2*R) (by linarith),support h q]
  linarith only [k]

theorem lost_integrable {f : ℝ → ℝ} (h : IntegrableOn f (Ioi a)) (R : ℝ) :
    IntegrableOn (lost R f) (Ioi a) := by
  have e : Continuous (fun t => 1 - cut R t) := continuous_const.sub (cut_smooth R).continuous
  apply Integrable.bdd_mul h e.aestronglyMeasurable (c:=1)
  filter_upwards with r
  rw [Real.norm_eq_abs,cut]
  exact abs_le.mpr ⟨by linarith [cutoff_le_one (2*r/R)],by linarith [cutoff_nonneg (2*r/R)]⟩

end Ricci5.ExactCut
