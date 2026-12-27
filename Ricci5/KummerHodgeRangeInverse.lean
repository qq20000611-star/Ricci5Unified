import Ricci5.KummerHodgeForcingLinear
import Ricci5.KummerUniformHodgeSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Algebraic inversion on the image of the smooth static Hodge operator,
with scale-independent bounds on differences of solutions. -/
noncomputable section
open Set Metric Function Filter Topology
namespace Ricci5.Kummer.Concentration
open CanonicalForm FibreWeight Schauder

set_option maxHeartbeats 1200000 in
theorem uniform_range_inverse {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ ε d C₀ C₁ : ℝ, 0<ε ∧ 0<d ∧ 0<C₀ ∧ 0<C₁ ∧ ∀ (P : BackgroundScale), SmallScale P ε →
      let D := smoothHodgeOperator P (hδ'.le.trans zero_le_one) hα.le hα'.le
      ∃ T : LinearMap.range D ≃ₗ[ℝ] smoothFields, (∀ f, D (T f)=f.val) ∧
        (∀ u, T (D.rangeRestrict u)=u) ∧ ∀ y : Resolved, ∃ (c : LocalPatch) (h : ℝ),
        d≤h ∧ h≤1 ∧ Admissible P h c ∧ (∃ x∈closedBall (0:E) (h/4), AtCoordinate P y x c) ∧
        ∀ f g : LinearMap.range D, (∀ z : Resolved,
          Real.sqrt (mass P δ ((T f).val-(T g).val) z)≤C₀*‖f.val-g.val‖) ∧
          GradientBound P δ α ((T f).val-(T g).val) c h (C₁*‖f.val-g.val‖) := by
  obtain ⟨ε,d,C₀,C₁,hε,hd,hC₀,hC₁,cover⟩ := uniform_hodge_schauder hδ hδ' hα hα'
  obtain ⟨η,hη,rigid⟩ := zero_forcing_rigidity hδ hδ' hα hα'
  refine ⟨min ε η,d,C₀,C₁,lt_min hε hη,hd,hC₀,hC₁,?_⟩
  intro P small
  let D := smoothHodgeOperator P (hδ'.le.trans zero_le_one) hα.le hα'.le
  have lower (v : ℝ) (hv : min ε η≤v) : SmallScale P v :=
    ⟨small.1.trans_le hv,small.2.1.trans_le hv,small.2.2.trans_le hv⟩
  have subD (u v : smoothFields) : D (u-v)=D u-D v :=
    physicalData_sub P (hδ'.le.trans zero_le_one) hα.le hα'.le u v
  have inj : Injective D := by
    intro u v eqn
    have dz : D (u-v)=0 := by rw [subD,eqn,sub_self]
    have bd : ForcingBound P δ α (physicalForcing P δ (u-v).val) ‖D (u-v)‖ := forcingData_bound _
    rw [dz,norm_zero] at bd
    have eq0 := rigid P (lower η (min_le_right _ _)) (u-v).val (u-v).property bd
    apply Subtype.ext; funext y; ext z
    exact sub_eq_zero.mp (congrArg (fun w : OneForm => w y z) eq0)
  let T := (LinearEquiv.ofInjective D inj).symm
  have right (f : LinearMap.range D) : D (T f)=f.val := LinearEquiv.ofInjective_symm_apply _ _
  refine ⟨T,right,fun u => T.apply_symm_apply u,?_⟩
  intro y
  obtain ⟨c,h,hh,h1,valid,site,H⟩ := cover P (lower ε (min_le_left _ _)) y
  refine ⟨c,h,hh,h1,valid,site,?_⟩
  intro f g
  have estimate := H (u:=(T f-T g).val) (T f-T g).property
  have size : smoothForcingNorm P (hδ'.le.trans zero_le_one) hα.le hα'.le (T f-T g).property=‖f.val-g.val‖ := by
    change ‖D (T f-T g)‖=_
    rw [subD,right,right]
  simpa only [size] using! estimate

/-- The small-scale corner contains all sufficiently small members of the
gluing family a=R^8 and S=R^2, for which the third parameter is R^14. -/
theorem model_small_scales {ε : ℝ} (hε : 0<ε) : ∃ R₀ : ℝ, 0<R₀ ∧ ∀ R∈Ioo (0:ℝ) R₀,
    ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 ∧ SmallScale P ε := by
  obtain ⟨d,dp,scales⟩ := small_background_scales
  have small (k : ℕ) (pos : k≠0) : ∀ᶠ R : ℝ in 𝓝 0, R^k<ε :=
    (isOpen_lt (continuous_id.pow k) continuous_const).mem_nhds (by simpa [pos] using hε)
  obtain ⟨r,rp,near⟩ := Metric.mem_nhds_iff.mp ((small 8 (by decide)).and ((small 2 (by decide)).and (small 14 (by decide))))
  refine ⟨min d r,lt_min dp rp,?_⟩
  intro R hr
  obtain ⟨P,ha,hS⟩ := scales R ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  have H := near (a:=R) (mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs,abs_of_pos hr.1] using hr.2.trans_le (min_le_right _ _)))
  refine ⟨P,ha,hS,ha ▸ H.1,hS ▸ H.2.1,?_⟩
  rw [ha,hS,show (R^8)^2/R^2=R^14 by field_simp [hr.1.ne']]
  exact H.2.2

end Ricci5.Kummer.Concentration
