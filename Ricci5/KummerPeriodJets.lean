import Ricci5.KummerPeriodNeighborhood

/-! Uniform bounds for the signed change of labels and its exact inverse. -/
noncomputable section
open Matrix Filter Set Topology Metric
open scoped Matrix.Norms.Operator
namespace Ricci5.Kummer.PeriodChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem slice_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {t : ℝ} {v : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f (t,v)) :
    ‖iteratedFDeriv ℝ n (fun y => f (t,y)) v‖≤‖iteratedFDeriv ℝ n f (t,v)‖ := by
  let L := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  let g := fun y : ℝ × E => f ((t,0)+y)
  have ht : (t,0)+L v=(t,v) := by simp [L]
  have hg : ContDiffAt ℝ n g (L v) := by
    exact (ht ▸ hf : ContDiffAt ℝ n f ((t,0)+L v)).comp (L v) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U,hU,hopen,hv⟩ := _root_.mem_nhds_iff.mp (hg.eventually (by simp))
  have hdiff : ContDiffOn ℝ n g U := fun y hy => (show ContDiffAt ℝ n g y from hU hy).contDiffWithinAt
  have hpre := hopen.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hdiff hopen.uniqueDiffOn hpre.uniqueDiffOn hv (i:=n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre hv,iteratedFDerivWithin_of_isOpen n hopen hv] at he
  have hL : ‖L‖≤1 := L.opNorm_le_bound zero_le_one (fun y => by simp [L,Prod.norm_def])
  have hfun : g ∘ L=(fun y => f (t,y)) := by funext y; simp [g,L]
  rw [←hfun,he]
  refine ((iteratedFDeriv ℝ n g (L v)).norm_compContinuousLinearMap_le _).trans ?_
  have hprod : (∏ _ : Fin n, ‖L‖)≤1 := by simpa using (pow_le_one₀ (norm_nonneg L) hL : ‖L‖^n≤1)
  have hjet : iteratedFDeriv ℝ n g (L v)=iteratedFDeriv ℝ n f (t,v) := by
    dsimp only [g]
    rw [iteratedFDeriv_comp_add_left,ht]
  simpa only [hjet,mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ n g (L v)))

theorem displacement_bound {t : ℝ} {q : Labels} (h : Regular (t,q)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (changeLabels t - id) q‖ ≤
      ‖iteratedFDeriv ℝ n remainder (t,q)‖ * |t| := by
  have sm : ContDiffAt ℝ n remainder (t,q) := h.1.of_le le_top
  have sl : ContDiffAt ℝ n (fun y => remainder (t,y)) q :=
    sm.comp q (contDiffAt_const.prodMk contDiffAt_id)
  have e : (changeLabels t - id) =ᶠ[𝓝 q] t • (fun y => remainder (t,y)) := h.2.2.2.2.1
  rw [(e.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_smul_apply sl,
    norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (slice_bound sm) (abs_nonneg _)

theorem uniform_jets (C : ℝ) :
    ∃ (r : ℝ) (K : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < K n) ∧
    ∀ t : ℝ, |t| ≤ r → ∀ q : Labels, ‖q‖ ≤ C →
      Regular (t,q) ∧
      ∀ n, ‖iteratedFDeriv ℝ n (changeLabels t - id) q‖ ≤ K n * |t| := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood C
  let U := Icc (-r) r ×ˢ closedBall (0:Labels) C
  have hU : IsCompact U := isCompact_Icc.prod (isCompact_closedBall _ _)
  have est (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ U, ‖iteratedFDeriv ℝ n remainder x‖ ≤ K := by
    have ct : ContinuousOn (fun x => ‖iteratedFDeriv ℝ n remainder x‖) U := by
      intro x hx
      have h := reg x.1 (abs_le.mpr hx.1) x.2 (mem_closedBall_zero_iff.mp hx.2)
      exact (h.1.differentiableAt_iteratedFDeriv (by simp)).continuousAt.norm.continuousWithinAt
    obtain ⟨L,l⟩ := hU.bddAbove_image ct
    exact ⟨max L 1,one_pos.trans_le (le_max_right _ _),fun x hx =>
      (l (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose K pos bound using est
  refine ⟨r,K,rp,pos,?_⟩
  intro t ht q hq
  have mem : (t,q) ∈ U := ⟨abs_le.mp ht,mem_closedBall_zero_iff.mpr hq⟩
  have h := reg t ht q hq
  exact ⟨h,fun n => (displacement_bound h n).trans
    (mul_le_mul_of_nonneg_right (bound n _ mem) (abs_nonneg t))⟩

/-- Physical period error is a² times the *relative* displacement.
The labels range over the full product of sixteen copies of ℝ³. -/
theorem physical_jets (C : ℝ) :
    ∃ (r : ℝ) (K : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < K n) ∧
    ∀ a : ℝ, a^4 ≤ r → ∀ t : ℝ, |t| = a^4 → ∀ p u : Labels, ‖p+u‖ ≤ C →
      Regular (t,p+u) ∧
      ∀ n, ‖iteratedFDeriv ℝ n
        (fun v => a^2 • changeLabels t (p+v) - a^2 • (p+v)) u‖ ≤ K n * a^6 := by
  obtain ⟨r,K,rp,kp,b⟩ := uniform_jets C
  refine ⟨r,K,rp,kp,?_⟩
  intro a ha t ht p u hu
  obtain ⟨h,get⟩ := b t (ht.trans_le ha) _ hu
  refine ⟨h,?_⟩
  intro n
  have sd : ContDiffAt ℝ n (changeLabels t) (p+u) :=
    (h.2.1.of_le le_top).comp (p+u) (contDiffAt_const.prodMk contDiffAt_id)
  have sm : ContDiffAt ℝ n (fun v => (changeLabels t - (id : Labels → Labels)) (p+v)) u :=
    (sd.sub contDiffAt_id).comp u (contDiffAt_const.add contDiffAt_id)
  have he : (fun v => a^2 • changeLabels t (p+v) - a^2 • (p+v)) =
      a^2 • (fun v => (changeLabels t - (id : Labels → Labels)) (p+v)) := by
    funext v
    simp [smul_sub]
  rw [he,iteratedFDeriv_const_smul_apply sm,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg a),iteratedFDeriv_comp_add_left]
  exact (mul_le_mul_of_nonneg_left (get n) (sq_nonneg a)).trans_eq (by rw [ht]; ring)

end Ricci5.Kummer.PeriodChart
