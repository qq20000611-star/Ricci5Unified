import Ricci5.KummerOrbitSlopeResidual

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
local instance instSlopeCauchyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


theorem small_mass_pair {r s L ε : ℝ} (rs : r < s) (lp : 0 ≤ L) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : C2 → ChartTriple,
      ContinuousOn f (closedBall (0:C2) s) → ContinuousOn g (closedBall (0:C2) s) →
      (∀ x ∈ closedBall (0:C2) s, ∀ y ∈ closedBall (0:C2) s, dist (f x) (f y) ≤ L*dist x y) →
      (∀ x ∈ closedBall (0:C2) s, ∀ y ∈ closedBall (0:C2) s, dist (g x) (g y) ≤ L*dist x y) →
      (∫ y in closedBall (0:C2) s, ‖f y-g y‖^2 ∂windowHaar) < δ →
      ∀ x ∈ closedBall (0:C2) r, dist (f x) (g x) < ε := by
  let ρ := min (s-r) (ε/(4*(L+1)))
  have rp : 0 < ρ := lt_min (sub_pos.mpr rs) (by positivity)
  have gap : L*ρ ≤ ε/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*(L+1))).mp
      (show ρ ≤ ε/(4*(L+1)) from min_le_right _ _)
    nlinarith
  have up := unitMass_pos
  refine ⟨unitMass*(ρ*ρ)^2*(ε/2)^2,by positivity,?_⟩
  intro f g cf cg hf hg small x hx
  by_contra! bad
  have sub : ball x ρ ⊆ closedBall (0:C2) s := by
    intro y hy
    exact mem_closedBall.mpr ((dist_triangle y x 0).trans (by
      linarith [mem_ball.mp hy,mem_closedBall.mp hx,show ρ ≤ s-r from min_le_left _ _]))
  have m := closedBall_subset_closedBall rs.le hx
  have ge (y) (hy : y ∈ ball x ρ) : (ε/2)^2 ≤ ‖f y-g y‖^2 := by
    have a := hf x m y (sub hy)
    have b := hg y (sub hy) x m
    have d := (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le lp).trans gap
    rw [dist_comm x y] at a
    rw [←dist_eq_norm]
    apply pow_le_pow_left₀ (by positivity)
    linarith [dist_triangle (f x) (f y) (g x),dist_triangle (f y) (g y) (g x)]
  have hi : IntegrableOn (fun y => ‖f y-g y‖^2) (closedBall (0:C2) s) windowHaar :=
    ((cf.sub cg).norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have lower := setIntegral_mono_on
    (integrableOn_const (μ:=windowHaar) (s:=ball x ρ) (C:=(ε/2)^2) measure_ball_lt_top.ne)
    (hi.mono_set sub) measurableSet_ball ge
  have vol : windowHaar.real (ball x ρ) = unitMass*(ρ*ρ)^2 := by rw [←rect_same,rect_mass x rp rp]
  rw [setIntegral_const,smul_eq_mul,vol] at lower
  exact small.not_ge (lower.trans (setIntegral_mono_set hi
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => sub h)))


theorem ResponseLaw.cauchy_mass (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) {b : ModeSite} (hb : CommonSite M (closedBall 0 d) b)
    (ha : a < d/2) (p : Labels) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ m in stepFilter ×ˢ stepFilter, ∀ u ∈ closedBall (0:Labels) a,
      (∫ x in closedBall (0:C2) r, ‖fieldSlope Y p m.1 u b x -
        fieldSlope Y p m.2 u b x‖^2 ∂windowHaar) < δ := by
  obtain ⟨c⟩ := data.inner_cover
  obtain ⟨C,cp,bd⟩ := data.field_coercive c b hb hr
  have ct : Continuous (fun t : ℝ => C*t^2) := by fun_prop
  obtain ⟨ε,ep,small⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds
      (ct.continuousAt.eventually (gt_mem_nhds (by simpa using dp : C*(0:ℝ)^2 < δ))))).exists
  obtain ⟨a',lt,le⟩ := exists_between ha
  have sub : closedBall (0:Labels) a' ⊆ ball (0:Labels) (d/2) := closedBall_subset_ball le
  have slope (u) (hu : u ∈ closedBall (0:Labels) a) (t : ℝ)
      (ht : u+t • p ∈ closedBall (0:Labels) a') :
      FieldApprox M (closedBall 0 d) (fieldSlope Y p t u) ∧
      ContinuousOn (fieldSlope Y p t u b) modeBall := by
    have m := closedBall_subset_ball ha hu
    have q := (h.approx _ (sub ht)).diff (h.approx u m) t⁻¹ t⁻¹
    refine ⟨?_,(((h.jets b hb).sm _ (sub ht)).continuousOn.sub
      ((h.jets b hb).sm _ m).continuousOn).const_smul t⁻¹⟩
    unfold fieldSlope
    simp only [smul_sub]
    exact q
  have ev := slope_stays (p:=p) lt
  filter_upwards [h.source_cauchy (data.symbol_jets hd mix) ha c p ep,prod_mem_prod ev ev] with m hm ht
  intro u hu
  obtain ⟨f,cf⟩ := slope u hu m.1 (ht.1 u hu)
  obtain ⟨g,cg⟩ := slope u hu m.2 (ht.2 u hu)
  have q := f.diff g 1 1
  simp only [one_smul] at q
  exact (bd u (closedBall_subset_closedBall (by linarith : a ≤ d) hu)
    _ q (cf.sub cg) ε ep (hm u hu)).trans_lt small


theorem ResponseLaw.uniform_cauchy (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) {b : ModeSite} (hb : CommonSite M (closedBall 0 d) b)
    (ha : a < d/2) (p : Labels) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    UniformCauchySeqOn (fun t : ℝ => fun z : Labels × C2 => fieldSlope Y p t z.1 b z.2)
      stepFilter (closedBall (0:Labels) a ×ˢ closedBall (0:C2) r) := by
  obtain ⟨a',lt,le⟩ := exists_between ha
  obtain ⟨s,rs,ss⟩ := exists_between hr.2
  obtain ⟨q,sq,qq⟩ := exists_between ss
  have hs : s ∈ Ioo (0:ℝ) (1/2) := ⟨hr.1.trans rs,ss⟩
  have sub : closedBall (0:C2) s ⊆ ball (0:C2) q := closedBall_subset_ball sq
  have est := (h.slope_estimate data hd mix hb le p 1).2
  obtain ⟨L,lp,lip⟩ := UniformJetSup.lip (k:=0) est (fun i => slopeSlice_regular (h.jets b hb) le i)
    (R:=q) ⟨hs.1.trans sq,qq⟩
  intro U hU
  obtain ⟨ε,ep,inc⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨δ,dp,small⟩ := small_mass_pair rs lp ep
  have ev := slope_stays (p:=p) lt
  filter_upwards [h.cauchy_mass data hd mix hb ha p hs dp,prod_mem_prod ev ev] with m hm ht
  rintro ⟨u,x⟩ ⟨hu,hx⟩
  have up := closedBall_subset_closedBall lt.le hu
  let i : SlopeIndex a' p := ⟨u,m.1,up,ht.1 u hu⟩
  let j : SlopeIndex a' p := ⟨u,m.2,up,ht.2 u hu⟩
  let B := fun k : SlopeIndex a' p => slopeSlice (chartView Y b) k
  have ct (k) : ContinuousOn (B k) (closedBall (0:C2) s) :=
    (slopeSlice_regular (h.jets b hb) le k).continuousOn.mono (closedBall_subset_ball ss)
  have l (k) (x) (hx : x ∈ closedBall (0:C2) s) (y) (hy : y ∈ closedBall (0:C2) s) :
      dist (B k x) (B k y) ≤ L * dist x y := by
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,
      (continuousMultilinearCurryFin0 ℝ C2 ChartTriple).symm.isometry.dist_eq] using lip 0 le_rfl k x (sub hx) y (sub hy)
  exact inc (small (B i) (B j) (ct i) (ct j) (l i) (l j) (hm u hu) x hx)

end Ricci5.Kummer.Forms.IndependentMarking
