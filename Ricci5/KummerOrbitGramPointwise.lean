import Ricci5.KummerOrbitGramProfiles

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


theorem gram_path_row {R B : ℝ} {p u v : Labels} {b : Tip} {z : ℝ}
    {F : GramInput → Fin 3 → Period} (i : Fin 3)
    (sm : ContDiffAt ℝ ∞ F (gramPath R p b z u))
    (bd : ‖fderiv ℝ F (gramPath R p b z u)‖ ≤ B) (hv : ‖v‖ ≤ 1) :
    let g := fun w => F (gramPath R p b z w) i
    DifferentiableAt ℝ g u ∧ ‖fderiv ℝ g u v‖ ≤ B := by
  let l := gramPath R p b z
  obtain ⟨d,e⟩ := gramPath_deriv R p u b z
  have a := (sm.differentiableAt (by simp)).hasFDerivAt.comp u d.hasFDerivAt
  have q := (ContinuousLinearMap.proj i : (Fin 3 → Period) →L[ℝ] Period).hasFDerivAt.comp u a
  intro g
  refine ⟨q.differentiableAt,?_⟩
  have eq : fderiv ℝ g u v = fderiv ℝ F (l u) (fderiv ℝ l u v) i := DFunLike.congr_fun q.fderiv v
  rw [eq]
  exact (norm_le_pi_norm _ _).trans (((fderiv ℝ F (l u)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((e v).trans hv)).trans bd))

theorem gram_parameter_estimate {R B : ℝ} {p u v : Labels} {b : Tip} {z : ℝ}
    {F : Labels → Fin 3 → Period} (S : Set Resolved) (y : Resolved)
    (hz : y ∉ S → z = 0) (rp : 0 < R) (bp : 0 < B) (hv : ‖v‖ ≤ 1)
    (eq : ∀ᶠ w in 𝓝 u, ∀ i, F w i = (1:Mat) i +
      R^32 • gramOuter (gramPath R p b z w) i + R^28 • gramInner (gramPath R p b z w) i)
    (a : ContDiffAt ℝ ∞ gramOuter (gramPath R p b z u))
    (d : ContDiffAt ℝ ∞ gramInner (gramPath R p b z u))
    (h : ‖fderiv ℝ gramOuter (gramPath R p b z u)‖ ≤ B)
    (k : ‖fderiv ℝ gramInner (gramPath R p b z u)‖ ≤ B) :
    ‖fun i => fderiv ℝ (fun w => F w i) u v‖ ≤
      B*R^32 + S.indicator (fun _ => B*R^28) y := by
  have nn : 0 ≤ S.indicator (fun _ => B*R^28) y := indicator_nonneg (fun _ _ => by positivity) _
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (by positivity) nn)).mpr
  intro i
  let g := fun w => gramOuter (gramPath R p b z w) i
  let f := fun w => gramInner (gramPath R p b z w) i
  obtain ⟨dg,lg⟩ := gram_path_row i a h hv
  obtain ⟨df,lf⟩ := gram_path_row i d k hv
  have e : (fun w => F w i) =ᶠ[𝓝 u] (fun w => (1:Mat) i + R^32 • g w + R^28 • f w) :=
    eq.mono fun w hw => hw i
  have dr := (((dg.hasFDerivAt.const_smul (R^32)).const_add ((1:Mat) i)).add
    (df.hasFDerivAt.const_smul (R^28))).congr_of_eventuallyEq e
  have t : fderiv ℝ (fun w => F w i) u v =
      R^32 • fderiv ℝ g u v + R^28 • fderiv ℝ f u v := DFunLike.congr_fun dr.fderiv v
  rw [t]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^32),mul_comm]
    exact mul_le_mul_of_nonneg_right lg (by positivity)
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^28),mul_comm]
    exact mul_le_mul_of_nonneg_right lf (by positivity)
  have zero : f = fun _ => (0:Period) := by
    funext w j
    simp [f,gramPath,gramInner,hz hy,shellMatrix_zero]
  simp [indicator_of_notMem hy,zero]


theorem gramRate_pointwise {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ (M : Labels → IndependentMarking) (P : BackgroundScale) (s : Tip → Bool)
      (p u : Labels), (∀ w, (M w).atlas = P) →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s ∧
        ∀ b, magnitude ((p+w) b) ∈ Icc c C) →
      ∀ v : Labels, ‖v‖ ≤ 1 → ∀ y,
      ‖gramRate M (fun w => normalizer (R^8) (p+w)) v u y‖ ≤
        B*R^32 + (responseShell (shellCeiling c ^ 2) ((2*shellCeiling C)^2) R).indicator
          (fun _ => B*R^28) y := by
  obtain ⟨r,B,rp,bp,bd⟩ := gram_profiles_uniform hc C
  refine ⟨min r 1,B,lt_min rp one_pos,bp,?_⟩
  intro R hr M P s p u atlas info v hv y
  obtain ⟨b,z,hz,zero,rep⟩ := wedge_shell_model hr.1 hc P y
  have rt : |-((R^8)^4)| ≤ r := by
    rw [abs_neg,abs_of_nonneg (by exact pow_nonneg (pow_nonneg hr.1.le 8) 4 : 0 ≤ (R^8)^4),←pow_mul]
    exact (pow_le_of_le_one hr.1.le (lt_min_iff.mp hr.2).2.le (by decide)).trans
      (lt_min_iff.mp hr.2).1.le
  have spec (w : Labels) (hw : ∀ i, magnitude ((p+w) i) ∈ Icc c C) :=
    bd (gramPath R p b z w) rt
      ((pi_norm_le_iff_of_nonneg (hc.le.trans (hw b).1 |>.trans (hw b).2)).mpr
        (fun i => (mag_sup _).1.trans (hw i).2)) (hw b) hz
  obtain ⟨_,a,d,h,k⟩ := spec u info.self_of_nhds.2
  let F := fun w i => (M w).axisGram (normalizer (R^8) (p+w)) y i
  apply gram_parameter_estimate (F:=F) _ y zero hr.1 bp hv _ a d h k
  filter_upwards [info] with w hw
  exact fun i => gram_profiles_eq hw.1 (rep (atlas w) hw.1 (hw.2 b)) (spec w hw.2).1 i


theorem relative_magnitude_strip {c C : ℝ} {p u : Labels}
    (band : ∀ b, magnitude (p b) ∈ Icc c C) (hu : ‖u‖ ≤ c/4) (b : Tip) :
    magnitude ((p+u) b) ∈ Icc (c/4) (2*(C+c/4)) := by
  have ub := (norm_le_pi_norm u b).trans hu
  constructor
  · apply le_trans _ (mag_sup _).1
    have t := norm_sub_le (p b+u b) (u b)
    rw [add_sub_cancel_right] at t
    change _ ≤ ‖p b+u b‖
    linarith only [t,ub,(band b).1,(mag_sup (p b)).2]
  · exact (mag_sup _).2.trans (mul_le_mul_of_nonneg_left
      ((norm_add_le (p b) (u b)).trans (add_le_add ((mag_sup _).1.trans (band b).2) ub))
      (by norm_num))

theorem relative_gram_mass {c C k D : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hk : 0 < k) (hd : 1 ≤ D) :
    ∃ ε F : ℝ, 0 < ε ∧ 0 ≤ F ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ (M : Labels → IndependentMarking) (P : BackgroundScale) (s : Tip → Bool)
      (p u : Labels), (∀ w, (M w).atlas = P) → (∀ b, magnitude (p b) ∈ Icc c C) →
      ‖u‖ < c/4 → (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ v : Labels, ‖v‖ ≤ 1 →
      ∃ f : Resolved → ℝ,
        (∀ y, ‖gramRate M (fun w => normalizer (R^8) (p+w)) v u y‖^2 ≤ f y) ∧
        Integrable f flatMeasure ∧
        (∫ y, rowWeight D k R y * f y ∂flatMeasure) ≤ F * errorSize (R^8)^2 := by
  let U := 2*(C+c/4)
  have cp : 0 < c/4 := by positivity
  have up : 0 < U := by unfold U; positivity
  obtain ⟨r,B,rp,_,pt⟩ := gramRate_pointwise cp U
  obtain ⟨F,fp,est⟩ := gram_envelope (pow_pos (shellCeiling_pos cp) 2)
    (pow_pos (mul_pos (by norm_num : (0:ℝ) < 2) (shellCeiling_pos up)) 2) hk hd B
  refine ⟨min r 1,F,lt_min rp one_pos,fp,?_⟩
  intro R hr M P s p u atlas band hu info v hv
  obtain ⟨rr,ro⟩ := lt_min_iff.mp hr.2
  apply est R ⟨hr.1,ro.le⟩ _
  apply pt R ⟨hr.1,rr⟩ M P s p u atlas _ v hv
  filter_upwards [info,isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)] with w hw h
  exact ⟨hw,relative_magnitude_strip band (mem_ball_zero_iff.mp h).le⟩

end Ricci5.Kummer.Forms.IndependentMarking
