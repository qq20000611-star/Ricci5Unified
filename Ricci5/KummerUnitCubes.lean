import Ricci5.KummerPhysicalCubes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Physical chart cubes for measuring the static Hodge forcing. The tests
are defined on one background at a time, independently of sequences. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration.UnitCubes
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

/-- A cap cube lies in the exact core. A shell cube stays in one punctured
lift and inside the affine chart. Windows lie in the actual flat exterior. -/
def Admissible (P : BackgroundScale) (h : ℝ) : LocalPatch → Prop
  | .core _ _ p => P.a*‖p‖≤1 ∧ ∀ x∈closedBall (0:E) h,
      P.a^2*radiusSq (CenteredCap.location p x)≤P.S
  | .shell _ s r z => P.a≤r ∧ r≤coreRadius ∧ flatNorm z=1 ∧ ∀ x∈closedBall (0:E) h,
      P.a≤‖lead s (location z x)‖ ∧ r^2*flatNorm (location z x)≤(3/4)*coreRadius^2
  | .window t => ∀ x∈closedBall (0:E) h, ∃ q : windowDomain t,
      q.val=complexCoordinates x ∧ windowParam t q∈exterior P.S

theorem Admissible.mono {P h d c} (H : Admissible P d c) (hd : h≤d) : Admissible P h c := by
  cases c with
  | core b s p => exact ⟨H.1,fun x hx => H.2 x (closedBall_subset_closedBall hd hx)⟩
  | shell b s r z => exact ⟨H.1,H.2.1,H.2.2.1,fun x hx => H.2.2.2 x (closedBall_subset_closedBall hd hx)⟩
  | window t => exact fun x hx => H x (closedBall_subset_closedBall hd hx)

/-- Each fixed point of either affine Eguchi--Hanson chart is tested
eventually on the whole unit cube. -/
theorem admissible_core_tail {P : ℕ → BackgroundScale}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (b : Tip) (s : Bool) (p : C2) : ∀ᶠ n in atTop, Admissible (P n) 1 (.core b s p) := by
  have loc : Continuous (CenteredCap.location p) :=
    CenteredCap.location_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨V,hV⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (radiusSq_continuous.comp loc).continuousOn
  have hv : Tendsto (fun n => ((P n).a^2/(P n).S)*V) atTop (𝓝 0) := by simpa using sep.mul_const V
  have hp : Tendsto (fun n => (P n).a*‖p‖) atTop (𝓝 0) := by simpa using ha.mul_const ‖p‖
  filter_upwards [hp.eventually_lt_const one_pos,hv.eventually_lt_const one_pos] with n hn h
  refine ⟨hn.le,fun x hx => ?_⟩
  have e := (le_abs_self _).trans (hV x hx)
  have v : (P n).a^2*V≤(P n).S := by
    rw [div_mul_eq_mul_div] at h
    simpa using ((div_lt_iff₀ (P n).hS).mp h).le
  exact (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans v


/-- The additional cap and shell bounds of the geometry project imply the
original physical tests. The converse is not needed and is not assumed. -/
theorem of_admissible {P h c} (H : Ricci5.Kummer.Concentration.Admissible P h c) :
    Admissible P h c := by
  cases c with
  | core b s p => exact ⟨H.1, H.2.2⟩
  | shell b s r z =>
    refine ⟨H.1, H.2.1, H.2.2.1, fun x hx => ?_⟩
    exact ⟨(H.2.2.2 x hx).1, (H.2.2.2 x hx).2.1⟩
  | window t => exact H

theorem admissible_shell_tail {P : ℕ → BackgroundScale} {r : ℕ → ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ n, 0<r n) (ratio : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (b : Tip) (s : Bool) {z : C2} (unit : flatNorm z=1) (hl : lead s z≠0) :
    ∃ h : ℝ, 0<h ∧ h≤1 ∧ ∀ᶠ n in atTop, Admissible (P n) h (.shell b s (r n) z) := by
  obtain ⟨h, hp', ho, H⟩ := Ricci5.Kummer.Concentration.admissible_shell_tail ha hr hp ratio b s unit hl
  exact ⟨h, hp', ho, H.mono fun _ hn => of_admissible hn⟩

theorem admissible_window_tail {P : ℕ → BackgroundScale} (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    {t : Torus} (ht : t∉range halfPeriod) :
    ∃ h : ℝ, 0<h ∧ h≤1 ∧ ∀ᶠ n in atTop, Admissible (P n) h (.window t) := by
  exact Ricci5.Kummer.Concentration.admissible_window_tail hS ht

end Ricci5.Kummer.Concentration.UnitCubes
