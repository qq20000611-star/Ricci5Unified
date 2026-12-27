import Ricci5.KummerCoreArithmetic
import Ricci5.KummerCapTestRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Physical chart cubes for measuring the static Hodge forcing. The tests
are defined on one background at a time, independently of sequences. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

/-- A cap cube lies in the exact core and its normalized frame is controlled.
A shell cube stays in a fixed annulus of a single punctured
lift and inside the affine chart. Windows lie in the actual flat exterior. -/
def Admissible (P : BackgroundScale) (h : ℝ) : LocalPatch → Prop
  | .core _ _ p => P.a*‖p‖≤1 ∧ h ≤ capTestRadius p ∧ ∀ x∈closedBall (0:E) h,
      P.a^2*radiusSq (CenteredCap.location p x)≤P.S
  | .shell _ s r z => P.a≤r ∧ r≤coreRadius ∧ flatNorm z=1 ∧ ∀ x∈closedBall (0:E) h,
      P.a≤‖lead s (location z x)‖ ∧ r^2*flatNorm (location z x)≤(3/4)*coreRadius^2 ∧
      1/2 ≤ flatNorm (location z x) ∧ flatNorm (location z x) ≤ 2
  | .window t => ∀ x∈closedBall (0:E) h, ∃ q : windowDomain t,
      q.val=complexCoordinates x ∧ windowParam t q∈exterior P.S

theorem Admissible.mono {P h d c} (H : Admissible P d c) (hd : h≤d) : Admissible P h c := by
  cases c with
  | core b s p => exact ⟨H.1,hd.trans H.2.1,fun x hx => H.2.2 x (closedBall_subset_closedBall hd hx)⟩
  | shell b s r z => exact ⟨H.1,H.2.1,H.2.2.1,fun x hx => H.2.2.2 x (closedBall_subset_closedBall hd hx)⟩
  | window t => exact fun x hx => H x (closedBall_subset_closedBall hd hx)

/-- Each fixed point of either affine Eguchi--Hanson chart is tested
eventually on a fixed positive cube. -/
theorem admissible_core_tail {P : ℕ → BackgroundScale}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (b : Tip) (s : Bool) (p : C2) : ∀ᶠ n in atTop, Admissible (P n) (capTestRadius p) (.core b s p) := by
  have loc : Continuous (CenteredCap.location p) :=
    CenteredCap.location_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨V,hV⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (radiusSq_continuous.comp loc).continuousOn
  have hv : Tendsto (fun n => ((P n).a^2/(P n).S)*V) atTop (𝓝 0) := by simpa using sep.mul_const V
  have hp : Tendsto (fun n => (P n).a*‖p‖) atTop (𝓝 0) := by simpa using ha.mul_const ‖p‖
  filter_upwards [hp.eventually_lt_const one_pos,hv.eventually_lt_const one_pos] with n hn h
  refine ⟨hn.le,le_rfl,fun x hx => ?_⟩
  have e := (le_abs_self _).trans (hV x (closedBall_subset_closedBall (capTestRadius_le_one p) hx))
  have v : (P n).a^2*V≤(P n).S := by
    rw [div_mul_eq_mul_div] at h
    simpa using ((div_lt_iff₀ (P n).hS).mp h).le
  exact (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans v

/-- Every fixed unit shell center with a valid side has a positive cube,
shared by all sufficiently late intermediate scales. -/
theorem admissible_shell_tail {P : ℕ → BackgroundScale} {r : ℕ → ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ n, 0<r n) (ratio : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (b : Tip) (s : Bool) {z : C2} (unit : flatNorm z=1) (hl : lead s z≠0) :
    ∃ h : ℝ, 0<h ∧ h≤1 ∧ ∀ᶠ n in atTop, Admissible (P n) h (.shell b s (r n) z) := by
  have loc : Continuous (location z) := location_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have leadC : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  have nz := norm_pos_iff.mpr hl
  have near : ∀ᶠ x in 𝓝 (0:E), ‖lead s z‖/2<‖lead s (location z x)‖ ∧
      1/2 < flatNorm (location z x) ∧ flatNorm (location z x)<2 := by
    apply Filter.Eventually.and
    · exact (isOpen_lt continuous_const (leadC.comp loc).norm).mem_nhds (by
        change ‖lead s z‖/2<‖lead s (location z 0)‖
        rw [location_zero]; exact half_lt_self nz)
    · apply Filter.Eventually.and
      · exact (isOpen_lt continuous_const (flatNorm_continuous.comp loc)).mem_nhds (by
          change 1/2 < flatNorm (location z 0)
          rw [location_zero,unit]
          norm_num)
      · exact (isOpen_lt (flatNorm_continuous.comp loc) continuous_const).mem_nhds (by simp [location_zero,unit])
  obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp near
  let h := min 1 (d/2)
  have size : Tendsto (fun n => (r n)^2*2) atTop (𝓝 0) := by simpa using (hr.pow 2).mul_const 2
  refine ⟨h,lt_min one_pos (half_pos hd),min_le_left _ _,?_⟩
  filter_upwards [ha.eventually_lt_const (half_pos nz),hr.eventually_lt_const
    coreRadius_pos,ratio.eventually_lt_const one_pos,
    size.eventually_lt_const (by core_bound : (0:ℝ)<(3/4)*coreRadius^2)] with n an rn rel small
  refine ⟨by simpa using ((div_lt_iff₀ (hp n)).mp rel).le,rn.le,unit,?_⟩
  intro x hx
  have here := ball (a:=x) (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hd))))
  exact ⟨an.le.trans here.1.le,(mul_le_mul_of_nonneg_left here.2.2.le (sq_nonneg _)).trans small.le,
    here.2.1.le,here.2.2.le⟩

theorem admissible_window_tail {P : ℕ → BackgroundScale} (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    {t : Torus} (ht : t∉range halfPeriod) :
    ∃ h : ℝ, 0<h ∧ h≤1 ∧ ∀ᶠ n in atTop, Admissible (P n) h (.window t) := by
  obtain ⟨d,hd,H⟩ := regular_window_exterior hS ht
  exact ⟨min 1 d,lt_min one_pos hd,min_le_left _ _,H.mono fun _ hn =>
    Admissible.mono (c:=.window t) hn (min_le_right _ _)⟩

end Ricci5.Kummer.Concentration
