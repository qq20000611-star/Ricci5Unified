import Ricci5.KummerOrbitTensorPrescribed

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instTailShellTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def tailCap (r : ℝ) : Set Resolved := capZone ∩ fourth 0 ⁻¹' Ici (r^4)

theorem tailCap_meas (r : ℝ) : MeasurableSet (tailCap r) :=
  capZone_open.measurableSet.inter ((fourth_continuous 0).measurable measurableSet_Ici)

def tailKernel (a : ℝ) (y : Resolved) := (radiusAt a y ^ 6)⁻¹

theorem tailKernel_nonneg (a : ℝ) (y : Resolved) : 0 ≤ tailKernel a y := by
  unfold tailKernel
  positivity

theorem tailKernel_integrable {a : ℝ} (ha : 0 < a) : Integrable (tailKernel a) flatMeasure := by
  have c : Continuous (radiusAt a) :=
    (fourth_continuous a).rpow_const (fun _ => Or.inr (by norm_num))
  have h : Continuous (tailKernel a) := (c.pow 6).inv₀ fun y =>
    (pow_pos (ha.trans_le (radius_lower ha y)) 6).ne'
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem tail_radius_four {a : ℝ} (ha : 0 < a) (y : Resolved) :
    radiusAt a y ^ 4 = fourth a y := by
  rw [radiusAt,←Real.rpow_mul_natCast (fourth_pos ha _).le]
  norm_num

theorem tail_radius_lower {a r : ℝ} (ha : 0 < a) {y : Resolved} (h : r^4 ≤ fourth 0 y) :
    r ≤ radiusAt a y := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (ha.trans_le (radius_lower ha y)).le
  rw [tail_radius_four ha]
  apply h.trans
  simp only [fourth,zero_pow (by decide : 4 ≠ 0),zero_add]
  exact le_add_of_nonneg_left (by positivity)

theorem tail_shell_step {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ y in tailCap r, tailKernel a y ∂flatMeasure) ≤
      (Fintype.card (Tip × Bool) : ℝ) * (8*unitMass*((16:ℝ)+1)^2) / r^2 +
      ∫ y in tailCap (2*r), tailKernel a y ∂flatMeasure := by
  let S := responseShell 1 16 r
  let f := tailKernel a
  have hi := tailKernel_integrable ha
  have hs := responseShell_meas 1 16 r
  have e (y) : (tailCap r).indicator f y ≤
      S.indicator (fun _ => (r^6)⁻¹) y + (tailCap (2*r)).indicator f y := by
    have u : 0 ≤ S.indicator (fun _ => (r^6)⁻¹) y := indicator_nonneg (fun _ _ => by positivity) _
    have v : 0 ≤ (tailCap (2*r)).indicator f y := indicator_nonneg (fun z _ => tailKernel_nonneg a z) _
    by_cases h : y ∈ tailCap r
    · rw [indicator_of_mem h]
      have l : r^4 ≤ fourth 0 y := h.2
      by_cases k : (2*r)^4 ≤ fourth 0 y
      · rw [indicator_of_mem (show y ∈ tailCap (2*r) from ⟨h.1,k⟩)]
        exact le_add_of_nonneg_left u
      have s : y ∈ S := ⟨h.1,by rw [one_mul];exact l,
        (not_le.mp k).le.trans_eq (by ring)⟩
      rw [indicator_of_mem s]
      exact (one_div_le_one_div_of_le (pow_pos hr 6)
        (pow_le_pow_left₀ hr.le (tail_radius_lower ha l) 6) |>.trans
          (by simp only [one_div];exact le_add_of_nonneg_right v)) |>.trans' (by simp [f,tailKernel])
    rw [indicator_of_notMem h]
    exact add_nonneg u v
  have j : Integrable (S.indicator (fun _ => (r^6)⁻¹)) flatMeasure := (integrable_const _).indicator hs
  have k := hi.indicator (tailCap_meas (2*r))
  rw [←integral_indicator (tailCap_meas r)]
  apply (integral_mono (hi.indicator (tailCap_meas r)) (j.add k) e).trans
  simp only [Pi.add_apply]
  rw [integral_add j k,integral_indicator hs,integral_indicator (tailCap_meas _),
    setIntegral_const,smul_eq_mul]
  refine add_le_add_left ?_ _
  exact (mul_le_mul_of_nonneg_right (responseShell_volume 1 (by norm_num : (0:ℝ) < 16) hr)
    (show 0 ≤ (r^6)⁻¹ by positivity)).trans_eq (by field_simp)


theorem tail_shell_integral :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a r : ℝ, 0 < a → 0 < r →
      (∫ y in tailCap r, tailKernel a y ∂flatMeasure) ≤ C / r^2 := by
  let D := (Fintype.card (Tip × Bool) : ℝ) * (8*unitMass*((16:ℝ)+1)^2)
  have dp : 0 ≤ D := by have := unitMass_pos; unfold D; positivity
  refine ⟨2*D,by positivity,?_⟩
  intro a r ha hr
  obtain ⟨m,hm⟩ := (isCompact_range (fourth_continuous 0)).bddAbove
  have b (n : ℕ) (t : ℝ) (ht : 0 < t) (h : m < ((2:ℝ)^n * t)^4) :
      (∫ y in tailCap t, tailKernel a y ∂flatMeasure) ≤ 2*D/t^2 := by
    induction n generalizing t with
    | zero =>
      simp only [pow_zero,one_mul] at h
      have e : tailCap t = ∅ := eq_empty_of_forall_notMem fun y hy =>
        (not_le_of_gt h) ((show t^4 ≤ fourth 0 y from hy.2).trans (hm (mem_range_self y)))
      rw [e,setIntegral_empty]
      positivity
    | succ n ih =>
      rw [pow_succ (2:ℝ) n,mul_assoc] at h
      apply (tail_shell_step ha ht).trans
      apply (add_le_add le_rfl (ih (2*t) (by positivity) h)).trans
      change D / t^2 + 2*D/(2*t)^2 ≤ 2*D/t^2
      field_simp
      linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((|m|+1)/r) (by norm_num : (1:ℝ)<2)
  have k := (div_lt_iff₀ hr).mp hn
  exact b n r hr ((lt_of_le_of_lt (le_abs_self _) (by linarith : |m| < 2^n*r)).trans_le
    (le_self_pow₀ (by linarith [abs_nonneg m]) (by decide)))

end Ricci5.Kummer.Forms.IndependentMarking
