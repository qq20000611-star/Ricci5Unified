import Ricci5.KummerOrbitResponseLaw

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
local instance instResponseEnergyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


theorem ResponseLaw.residual (h : ResponseLaw M A T d Y R)
    (sym : ∀ b, CommonSite M (closedBall 0 d) b → MixedJets (chartView (siteSymbol M A T) b) (d/2))
    (ha : a < d/2) (b : ModeSite) (hb : CommonSite M (closedBall 0 d) b)
    {r : ℝ} (hr : r < 1/2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ closedBall (0:Labels) a, ∀ v ∈ closedBall (0:Labels) a,
      ∀ x ∈ closedBall (0:C2) r,
      ‖siteSymbol M A T u b x (Y v b x - Y u b x)‖ ≤ L * ‖v-u‖ := by
  obtain ⟨C,cp,coef⟩ := (sym b hb).site_lip ha hr
  obtain ⟨D,dp,src⟩ := (h.rhs b hb).site_lip ha hr
  have sub : closedBall (0:Labels) a ×ˢ closedBall (0:C2) r ⊆ spatialDomain (d/2) :=
    prod_mono (closedBall_subset_ball ha) (closedBall_subset_ball hr)
  obtain ⟨E,bd⟩ := ((isCompact_closedBall (0:Labels) a).prod
    (isCompact_closedBall (0:C2) r)).exists_bound_of_continuousOn
    (f:=chartView Y b) ((h.jets b hb).continuous.mono sub)
  refine ⟨D+C*max 0 E,by positivity,?_⟩
  intro u hu v hv x hx
  let Q := fun t => siteSymbol M A T t b x
  have e (t) (ht : t ∈ closedBall (0:Labels) a) : Q t (Y t b x) = R t b x :=
    h.eq b hb (t,x) (sub ⟨ht,hx⟩)
  have eq : Q u (Y v b x - Y u b x) = R v b x - R u b x - (Q v-Q u) (Y v b x) := by
    rw [map_sub,_root_.sub_apply,e u hu,e v hv]
    abel
  have p : ‖Q v-Q u‖ ≤ C*‖v-u‖ := coef u hu v hv x hx
  have q : ‖Y v b x‖ ≤ max 0 E := (bd (v,x) ⟨hv,hx⟩).trans (le_max_right _ _)
  change ‖Q u _‖ ≤ _
  rw [eq,add_mul,mul_right_comm C]
  exact (norm_sub_le _ _).trans (add_le_add (src u hu v hv x hx)
    (((Q v-Q u).le_opNorm _).trans (mul_le_mul p q (norm_nonneg _) (by positivity))))

theorem ResponseLaw.cover_residual (h : ResponseLaw M A T d Y R)
    (sym : ∀ b, CommonSite M (closedBall 0 d) b → MixedJets (chartView (siteSymbol M A T) b) (d/2))
    (ha : a < d/2) (c : InnerCover M (closedBall 0 d)) :
    ∃ L : ℝ, 0 < L ∧ ∀ u ∈ closedBall (0:Labels) a, ∀ v ∈ closedBall (0:Labels) a,
      c.sourceBound A T u (Y v - Y u) (L*‖v-u‖) := by
  have ev : ∀ᶠ L : ℝ in atTop, ∀ b ∈ c.sites,
      ∀ u ∈ closedBall (0:Labels) a, ∀ v ∈ closedBall (0:Labels) a,
      ∀ x ∈ closedBall (0:C2) c.radius,
      ‖siteSymbol M A T u b x (Y v b x - Y u b x)‖ ≤ L * ‖v-u‖ := by
    apply (eventually_all_finset c.sites).mpr
    intro b hb
    obtain ⟨B,_,bd⟩ := h.residual sym ha b (c.active b hb) c.valid.2
    filter_upwards [eventually_ge_atTop B] with L hL
    exact fun u hu v hv x hx => (bd u hu v hv x hx).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  obtain ⟨L,lp,bd⟩ := ((eventually_gt_atTop (0:ℝ)).and ev).exists
  exact ⟨L,lp,fun u hu v hv b hb => bd b hb u hu v hv⟩


def SiteLipschitz (M : Labels → IndependentMarking) (d : ℝ) (Y : Labels → ChartField) : Prop :=
  ∀ a < d/2, ∀ b, CommonSite M (closedBall 0 d) b → ∀ r ∈ Ioo (0:ℝ) (1/2),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ closedBall (0:Labels) a, ∀ v ∈ closedBall (0:Labels) a,
      (∫ x in closedBall (0:C2) r, ‖Y v b x - Y u b x‖^2 ∂windowHaar) ≤ C*‖v-u‖^2

theorem ResponseLaw.lipschitz (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) : SiteLipschitz M d Y := by
  intro a ha b act r hr
  obtain ⟨c⟩ := data.inner_cover
  obtain ⟨L,lp,src⟩ := h.cover_residual (data.symbol_jets hd mix) ha c
  obtain ⟨D,dp,bd⟩ := data.field_coercive c b act hr
  refine ⟨D*L^2,by positivity,?_⟩
  intro u hu v hv
  by_cases e : v = u
  · subst v; simp
  have m := closedBall_subset_ball ha hu
  have n := closedBall_subset_ball ha hv
  have ap : FieldApprox M (closedBall 0 d) (Y v - Y u) := by
    have q := (h.approx v n).diff (h.approx u m) 1 1
    simp only [one_smul] at q
    exact q
  have ct : ContinuousOn ((Y v - Y u) b) modeBall :=
    ((h.jets b act).sm v n).continuousOn.sub ((h.jets b act).sm u m).continuousOn
  have nz := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  have t := bd u (closedBall_subset_closedBall (by linarith : a ≤ d) hu)
    _ ap ct _ (mul_pos lp nz) (src u hu v hv)
  rw [mul_pow,←mul_assoc] at t
  exact t

def secondChord (Y : Labels → ChartField) (u v : Labels) (b : ModeSite) (x : C2) :=
  ‖v-u‖⁻¹ • (Y v b x - Y u b x)

abbrev ParamPair (a : ℝ) := (closedBall (0:Labels) a) × (closedBall (0:Labels) a)

theorem SiteLipschitz.mass (h : SiteLipschitz M d Y) (ha : a < d/2)
    (b : ModeSite) (act : CommonSite M (closedBall 0 d) b) :
    UniformMass (fun i : ParamPair a => secondChord Y i.1.val i.2.val b) 0 := by
  intro r hr
  obtain ⟨C,cp,bd⟩ := h a ha b act r hr
  refine ⟨C,cp,?_⟩
  intro i l _ hl
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := i
  have e : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst l
  simp only [jetList,massOf,Pi.one_apply,one_pow,one_mul,secondChord,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_norm,mul_pow,inv_pow]
  rw [integral_const_mul]
  by_cases q : v = u
  · subst v; simpa using cp
  have nz := norm_pos_iff.mpr (sub_ne_zero.mpr q)
  rw [inv_mul_le_iff₀ (by positivity),mul_comm _ C]
  exact bd u hu v hv

end Ricci5.Kummer.Forms.IndependentMarking
