import Ricci5.KummerOrbitLabelAffine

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


open PoleFrame

def gramSlope (b : Tip) : Labels →L[ℝ] GramInput :=
  ((0 : Labels →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Labels)).prod
    ((ContinuousLinearMap.proj b : Labels →L[ℝ] Period).prod (0 : Labels →L[ℝ] ℝ))

theorem gramSlope_short (b : Tip) (v : Labels) (h : ‖v‖ ≤ 1) : ‖gramSlope b v‖ ≤ 1 := by
  change ‖(((0:ℝ),v),(v b,(0:ℝ)))‖ ≤ 1
  simp [Prod.norm_def,h,(norm_le_pi_norm v b).trans h]

theorem gramPath_affine (R : ℝ) (p : Labels) (b : Tip) (z : ℝ) :
    gramPath R p b z = fun w => gramPath R p b z 0 + gramSlope b w := by
  funext w
  simp [gramPath,gramSlope]

def gramCompact (r c C : ℝ) :=
  (Icc (-r) r ×ˢ closedBall (0:Labels) C) ×ˢ
    (annulus c C ×ˢ Icc 0 (2*shellCeiling C))

theorem gramCompact_compact (r c C : ℝ) : IsCompact (gramCompact r c C) :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    ((compact_annulus _ _).prod isCompact_Icc)

theorem gramCompact_bound {r c C : ℝ} {F : GramInput → Fin 3 → Period}
    (sm : ∀ x ∈ gramCompact r c C, ContDiffAt ℝ ∞ F x) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R p b z u, (∀ᶠ w in 𝓝 u, gramPath R p b z w ∈ gramCompact r c C) →
    ∀ i l, ShortLabels l → l.length = n →
      ‖labelJet l (fun w => F (gramPath R p b z w) i) u‖ ≤ B := by
  have ds : ContinuousOn (iteratedFDeriv ℝ n F) (gramCompact r c C) :=
    fun x hx => ((sm x hx).iteratedFDeriv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B,bd⟩ := (gramCompact_compact r c C).exists_bound_of_continuousOn ds
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro R p b z u mem i l hs hn
  let L : (Fin 3 → Period) →L[ℝ] Period := ContinuousLinearMap.proj i
  have sg : ContDiff ℝ ∞ (gramPath R p b z) := by
    rw [gramPath_affine]
    exact contDiff_const.add (gramSlope b).contDiff
  have h : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ (F ∘ gramPath R p b z) w :=
    mem.mono fun w hw => (sm _ hw).comp w sg.contDiffAt
  change ‖labelJet l (L ∘ (F ∘ gramPath R p b z)) u‖ ≤ _
  rw [(labelJet_linear l L h).self_of_nhds,Function.comp_apply]
  apply (norm_le_pi_norm (labelJet l (F ∘ gramPath R p b z) u) i).trans
  obtain ⟨v,hv,eq⟩ := labelJet_affine (E:=Fin 3 → Period) l hs (gramSlope b) (gramSlope_short b) hn
  have m := mem.self_of_nhds
  rw [gramPath_affine] at m ⊢
  unfold Function.comp
  rw [eq F _ u ((sm _ m).of_le (by simp))]
  exact ((iteratedFDeriv ℝ n F _).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i))).trans
        ((bd _ m).trans (le_max_left _ _)))


theorem gramLabelJet_pointwise {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ (M : Labels → IndependentMarking) (P : BackgroundScale) (s : Tip → Bool)
      (p u : Labels), (∀ w, (M w).atlas = P) →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s ∧
        ∀ b, magnitude ((p+w) b) ∈ Icc c C) →
      ∀ l, ShortLabels l → l ≠ [] → l.length = n → ∀ y,
      ‖gramLabelJet M (fun w => normalizer (R^8) (p+w)) l u y‖ ≤
        B*R^32 + (responseShell (shellCeiling c ^ 2) ((2*shellCeiling C)^2) R).indicator
          (fun _ => B*R^28) y := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood C
  have ok (x : GramInput) (hx : x ∈ gramCompact r c C) :=
    reg _ (abs_le.mpr hx.1.1) _ (mem_closedBall_zero_iff.mp hx.1.2)
  have sm (x : GramInput) (hx : x ∈ gramCompact r c C) :=
    gram_profiles_smooth (x:=x) (ok x hx) (hc.trans_le hx.2.1.1)
  refine ⟨min r 1,lt_min rp one_pos,?_⟩
  intro n
  obtain ⟨G,gp,outer⟩ := gramCompact_bound (fun x hx => (sm x hx).1) n
  obtain ⟨J,jp,inner⟩ := gramCompact_bound (fun x hx => (sm x hx).2) n
  let B := max G J
  have bp : 0 ≤ B := gp.trans (le_max_left _ _)
  refine ⟨B,bp,?_⟩
  intro R hr M P s p u atlas info l hs ne hn y
  obtain ⟨b,z,hz,zero,rep⟩ := wedge_shell_model hr.1 hc P y
  have rt : |-((R^8)^4)| ≤ r := by
    rw [abs_neg,abs_of_nonneg (pow_nonneg (pow_nonneg hr.1.le 8) 4),←pow_mul]
    exact (pow_le_of_le_one hr.1.le (lt_min_iff.mp hr.2).2.le (by decide)).trans
      (lt_min_iff.mp hr.2).1.le
  have mem : ∀ᶠ w in 𝓝 u, gramPath R p b z w ∈ gramCompact r c C := by
    filter_upwards [info] with w hw
    have norm : ‖p+w‖ ≤ C := (pi_norm_le_iff_of_nonneg
      ((hc.le.trans (hw.2 b).1).trans (hw.2 b).2)).mpr fun i => (mag_sup _).1.trans (hw.2 i).2
    exact ⟨⟨abs_le.mp rt,mem_closedBall_zero_iff.mpr norm⟩,hw.2 b,hz⟩
  let S := responseShell (shellCeiling c ^ 2) ((2*shellCeiling C)^2) R
  have nn : 0 ≤ S.indicator (fun _ => B*R^28) y := indicator_nonneg (fun _ _ => by positivity) _
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (by positivity) nn)).mpr
  intro i
  let f := fun w => gramOuter (gramPath R p b z w) i
  let g := fun w => gramInner (gramPath R p b z w) i
  have sg : ContDiff ℝ ∞ (gramPath R p b z) := by
    rw [gramPath_affine]
    exact contDiff_const.add (gramSlope b).contDiff
  have sf : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f w :=
    mem.mono fun w hw => (contDiffAt_pi.mp (sm _ hw).1 i).comp w sg.contDiffAt
  have si : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ g w :=
    mem.mono fun w hw => (contDiffAt_pi.mp (sm _ hw).2 i).comp w sg.contDiffAt
  have model : ∀ᶠ w in 𝓝 u, (M w).axisGram (normalizer (R^8) (p+w)) y i =
      (1:Mat) i + R^32 • f w + R^28 • g w := by
    filter_upwards [mem,info] with w hw hm
    exact gram_profiles_eq hm.1 (rep (atlas w) hm.1 (hm.2 b)) (ok _ hw) i
  rw [gramLabelJet,labelJet_model ne model sf si]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^32),mul_comm]
    exact mul_le_mul_of_nonneg_right ((outer R p b z u mem i l hs hn).trans
      (le_max_left _ _)) (by positivity)
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^28),mul_comm]
    exact mul_le_mul_of_nonneg_right ((inner R p b z u mem i l hs hn).trans
      (le_max_right _ _)) (by positivity)
  have e : g = fun _ => (0:Period) := by
    funext w j
    simp [g,gramPath,gramInner,zero hy,shellMatrix_zero]
  rw [e,labelJet_constant ne,Pi.zero_apply,smul_zero,norm_zero]
  exact nn

theorem relative_gram_all_mass {c C k D : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hk : 0 < k) (hd : 1 ≤ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ F : ℝ, 0 ≤ F ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ (M : Labels → IndependentMarking) (P : BackgroundScale) (s : Tip → Bool)
      (p u : Labels), (∀ w, (M w).atlas = P) → (∀ b, magnitude (p b) ∈ Icc c C) →
      ‖u‖ < c/4 → (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ l, ShortLabels l → l ≠ [] → l.length = n →
      ∃ f : Resolved → ℝ,
        (∀ y, ‖gramLabelJet M (fun w => normalizer (R^8) (p+w)) l u y‖^2 ≤ f y) ∧
        Integrable f flatMeasure ∧
        (∫ y, rowWeight D k R y * f y ∂flatMeasure) ≤ F * errorSize (R^8)^2 := by
  let U := 2*(C+c/4)
  have cp : 0 < c/4 := by positivity
  have up : 0 < U := by unfold U; positivity
  obtain ⟨r,rp,all⟩ := gramLabelJet_pointwise cp U
  refine ⟨min r 1,lt_min rp one_pos,?_⟩
  intro n
  obtain ⟨B,_,pt⟩ := all n
  obtain ⟨F,fp,est⟩ := gram_envelope (pow_pos (shellCeiling_pos cp) 2)
    (pow_pos (mul_pos (by norm_num : (0:ℝ) < 2) (shellCeiling_pos up)) 2) hk hd B
  refine ⟨F,fp,?_⟩
  intro R hr M P s p u atlas band hu info l hs ne hn
  obtain ⟨rr,ro⟩ := lt_min_iff.mp hr.2
  apply est R ⟨hr.1,ro.le⟩ _
  apply pt R ⟨hr.1,rr⟩ M P s p u atlas _ l hs ne hn
  filter_upwards [info,isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)] with w hw h
  exact ⟨hw,relative_magnitude_strip band (mem_ball_zero_iff.mp h).le⟩

end Ricci5.Kummer.Forms.IndependentMarking
