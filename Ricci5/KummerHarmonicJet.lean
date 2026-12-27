import Ricci5.KummerHarmonicMoments

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Scale-uniform control of the inverse harmonic matrix, including every
relative-period derivative of the deviation from the identity. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000
open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

abbrev Periods := Tip → Period
local notation "∞" => (⊤ : ℕ∞)

private def pack : (Fin 3 → Fin 3 → ℝ) →L[ℝ] TripleMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Matrix.of x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem intersection_smooth : ContDiff ℝ ∞ intersection := by
  let f := fun p : Periods => fun i j : Fin 3 =>
    (1 : TripleMatrix) i j - (∑ b, p b i * p b j)/2
  have h : ContDiff ℝ ∞ f := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    unfold f
    fun_prop
  exact pack.contDiff.comp h

theorem inv_smooth {p : Periods} (hp : ‖p‖ ≤ 1/8) :
    ContDiffAt ℝ ∞ (fun q => (intersection q)⁻¹) p := by
  have e : IsUnit (intersection p) :=
    (intersection p).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (gram_inverse hp).1)
  have sm : ContDiffAt ℝ ∞ Ring.inverse (intersection p) :=
    contDiffAt_ringInverse ℝ e.unit
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact sm.comp p intersection_smooth.contDiffAt

def removeMoments (M : IndependentMarking) (p : Periods) (f : Resolved → Period) :=
  f - M.basisTerm (harmonicCoeff p f)

def scaledError (x : ℝ × Periods) :=
  (intersection (x.1^2 • x.2))⁻¹ * (1 - intersection x.2)

theorem scaled_smooth {x : ℝ × Periods} (h : ‖x.1^2 • x.2‖ ≤ 1/8) :
    ContDiffAt ℝ ∞ scaledError x :=
  ((inv_smooth h).comp x (show ContDiffAt ℝ ∞ (fun z : ℝ × Periods => z.1^2 • z.2) x by
    fun_prop)).mul (contDiffAt_const.sub (intersection_smooth.contDiffAt.comp x contDiffAt_snd))

theorem factored_gram (a : ℝ) (q : Periods) :
    1 - intersection (a^2 • q) = a^4 • (1 - intersection q) := by
  ext i j
  simp only [Matrix.sub_apply,intersection,sub_sub_cancel,Matrix.smul_apply,smul_eq_mul,
    Pi.smul_apply,←mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

theorem factored_inverse {a : ℝ} {q : Periods} (h : ‖a^2 • q‖ ≤ 1/8) :
    (intersection (a^2 • q))⁻¹ - 1 = a^4 • scaledError (a,q) := by
  change _ = a^4 • ((intersection (a^2 • q))⁻¹ * (1 - intersection q))
  rw [← mul_smul_comm,← factored_gram,mul_sub,mul_one,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gram_inverse h).1)]

private theorem fixed_matrix_bound {f : ℝ × Periods → TripleMatrix} {t : ℝ} {v : Periods} {n : ℕ}
    (hf : ContDiffAt ℝ n f (t,v)) :
    ‖iteratedFDeriv ℝ n (fun y => f (t,y)) v‖≤‖iteratedFDeriv ℝ n f (t,v)‖ := by
  let L := (0 : Periods →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Periods)
  let g := fun y : ℝ × Periods => f ((t,0)+y)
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

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 350000
private theorem small_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (Icc 0 r ×ˢ closedBall (0:E) C) ∧
      ∀ x ∈ Icc 0 r ×ˢ closedBall (0:E) C, ‖x.1^2 • x.2‖ < 1/8 := by
  have small : ∀ᶠ a : ℝ in 𝓝 0, a^2*C < 1/8 :=
    (show Continuous (fun a : ℝ => a^2*C) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by norm_num)
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp small
  let U := Icc 0 (r/2) ×ˢ closedBall (0:E) C
  have hU : IsCompact U := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hl (x : ℝ × E) (hx : x ∈ U) : ‖x.1^2 • x.2‖ < 1/8 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx.2) (sq_nonneg _)).trans_lt ?_
    exact inc (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_nonneg hx.1.1]; exact hx.1.2.trans_lt (half_lt_self hr)))
  exact ⟨r/2,half_pos hr,hU,hl⟩

private theorem compact_generic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × E → F)
    (smooth : ∀ x : ℝ × E, ‖x.1^2 • x.2‖ ≤ 1/8 → ContDiffAt ℝ ∞ f x) (C : ℝ) :
    ∃ ε : ℝ, ∃ K : ℕ → ℝ, 0 < ε ∧ (∀ n, 0 < K n) ∧
    ∀ a ∈ Icc 0 ε, ∀ q : E, ‖q‖ ≤ C →
      ‖a^2 • q‖ < 1/8 ∧ ∀ n, ‖iteratedFDeriv ℝ n f (a,q)‖ ≤ K n := by
  obtain ⟨r,hr,hU,hl⟩ := small_box (E:=E) C
  let U := Icc 0 r ×ˢ closedBall (0:E) C
  have est (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ U, ‖iteratedFDeriv ℝ n f x‖ ≤ K := by
    have ct : ContinuousOn (fun x => ‖iteratedFDeriv ℝ n f x‖) U := by
      intro x hx
      exact ((smooth x (hl x hx).le).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).continuousAt.norm.continuousWithinAt
    obtain ⟨L,l⟩ := hU.bddAbove_image ct
    exact ⟨max L 1,one_pos.trans_le (le_max_right _ _),fun x hx =>
      (l (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose K pos bound using est
  refine ⟨r,K,hr,pos,?_⟩
  intro a ha q hq
  have mem : (a,q) ∈ U := ⟨ha,mem_closedBall_zero_iff.mpr hq⟩
  exact ⟨hl _ mem, fun n => bound n _ mem⟩

theorem compact_scaled_estimate (C : ℝ) :
    ∃ ε : ℝ, ∃ K : ℕ → ℝ, 0 < ε ∧ (∀ n, 0 < K n) ∧
    ∀ a ∈ Icc 0 ε, ∀ q : Periods, ‖q‖ ≤ C →
      ‖a^2 • q‖ < 1/8 ∧ ∀ n, ‖iteratedFDeriv ℝ n scaledError (a,q)‖ ≤ K n := by
  exact compact_generic scaledError (fun x hx => scaled_smooth (x:=x) hx) C

theorem jet_scaled_estimate {a : ℝ} {p u : Periods} (lt : ‖a^2 • (p+u)‖ < 1/8) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v => (intersection (relativePeriod a p v))⁻¹ - 1) u‖ ≤
    ‖iteratedFDeriv ℝ n scaledError (a,p+u)‖ * a^4 := by
  have cd : ContDiff ℝ ∞ (fun v : Periods => a^2 • (p+v)) := by fun_prop
  have sm : ContDiffAt ℝ n scaledError (a,p+u) :=
    (scaled_smooth (x:=(a,p+u)) lt.le).of_le (WithTop.coe_le_coe.mpr le_top)
  let g := fun v => scaledError (a,v)
  have sg : ContDiffAt ℝ n g (p+u) := sm.comp (p+u) (contDiffAt_const.prodMk contDiffAt_id)
  have sg' : ContDiffAt ℝ n (fun v => g (p+v)) u :=
    sg.comp u (contDiffAt_const.add contDiffAt_id)
  have e : (fun v => (intersection (relativePeriod a p v))⁻¹ - 1) =ᶠ[𝓝 u]
      (a^4) • (fun v => g (p+v)) := by
    filter_upwards [cd.continuous.continuousAt.norm.eventually_lt continuousAt_const lt] with v hv
    exact factored_inverse (a:=a) (q:=p+v) hv.le
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ e n).eq_of_nhds,iteratedFDeriv_const_smul_apply (a:=a^4) sg',norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ a^4),iteratedFDeriv_comp_add_left,mul_comm]
  exact mul_le_mul_of_nonneg_right (fixed_matrix_bound sm) (by positivity)

theorem uniform_inverse_jets (C : ℝ) :
    ∃ ε : ℝ, ∃ K : ℕ → ℝ, 0 < ε ∧ (∀ n, 0 < K n) ∧
    ∀ a ∈ Icc 0 ε, ∀ p u : Periods, ‖p+u‖ ≤ C →
      ‖relativePeriod a p u‖ < 1/8 ∧
      ContDiffAt ℝ ∞ (fun v => (intersection (relativePeriod a p v))⁻¹) u ∧
      ∀ n, ‖iteratedFDeriv ℝ n (fun v => (intersection (relativePeriod a p v))⁻¹ - 1) u‖ ≤
        K n * a^4 := by
  obtain ⟨ε,K,ep,kp,get⟩ := compact_scaled_estimate C
  refine ⟨ε,K,ep,kp,?_⟩
  intro a ha p u hu
  obtain ⟨lt,bound⟩ := get a ha (p+u) hu
  have cd : ContDiff ℝ ∞ (fun v : Periods => a^2 • (p+v)) := by fun_prop
  refine ⟨lt,?_,fun n => (jet_scaled_estimate (a:=a) (p:=p) (u:=u) lt n).trans
    (mul_le_mul_of_nonneg_right (bound n) (by positivity))⟩
  have h := (inv_smooth lt.le).comp u cd.contDiffAt
  exact h

end Ricci5.Kummer.Forms.IndependentMarking
