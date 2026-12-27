import Ricci5.KummerOrbitCriticalZoom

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
local instance instCriticalFieldTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}
  {u : Labels}


theorem weighted_source_error {W g : Resolved → ℝ} (wc : Continuous W)
    (gi : Integrable g flatMeasure) (e : ℝ) :
    (∫ y, W y * (2*g y + e) ∂flatMeasure) =
      2*(∫ y, W y * g y ∂flatMeasure) + e*(∫ y, W y ∂flatMeasure) := by
  obtain ⟨_,bc⟩ := isCompact_univ.exists_bound_of_continuousOn wc.continuousOn
  have wg : Integrable (fun y => W y * g y) flatMeasure :=
    gi.bdd_mul wc.aestronglyMeasurable (ae_of_all _ fun y => bc y (mem_univ y))
  have wi : Integrable W flatMeasure := wc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [mul_add,mul_left_comm (W _) (2:ℝ),mul_comm (W _) e]
  rw [integral_add (wg.const_mul 2) (wi.const_mul e),integral_const_mul,integral_const_mul]

theorem field_mass_limit {m I B C L J N : ℝ} (h : ∀ η : ℝ, 0 < η →
    B*I ≤ B*(m*(2*η^2)) + 2*(C*(180*(2*J + 2*(L*η)^2*N)))) :
    B*I ≤ C*720*J := by
  let f := fun η : ℝ => B*(m*(2*η^2)) + 2*(C*(180*(2*J + 2*(L*η)^2*N)))
  have t : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (show Continuous f by unfold f; fun_prop).continuousWithinAt
  exact (ge_of_tendsto t (Eventually.mono self_mem_nhdsWithin (fun η hη => h η hη))).trans_eq (by unfold f; ring)


theorem VariationData.critical_field (a : VariationData M A T P S) (c : InnerCover M S)
    (b : ModeSite) (act : CommonSite M S b) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2))
    (hu : u ∈ S) {Y : ChartField} (hy : FieldApprox M S Y) (ct : ContinuousOn (Y b) modeBall)
    {p : Labels} {s : Tip → Bool} {R k D K₀ q E H : ℝ}
    (sol : (M u).PointwiseSolution (A u) (R^8) K₀ q E H (correctionOrbit T u))
    (real : (M u).Realizes p s) (det : (M u).densityClose) (hn : A u * intersection p * (A u)ᵀ = 1)
    (rp : 0 < R) (kp : 0 < k) (hd : 1 ≤ D) (reg : (M u).ShiftRegion k (D*R^8) R)
    (sm : |K₀*gain (R^8)| ≤ 1/8) (tiny : criticalRate D * (K₀*gain (R^8))^2 ≤ 1/4)
    {g : Resolved → ℝ} (gi : Integrable g flatMeasure)
    (src : ∀ y, ‖siteSymbol M A T u (c.site y) ((c.site y).coord y)
      (Y (c.site y) ((c.site y).coord y))‖^2 ≤ g y)
    {B C : ℝ} (bp : 0 ≤ B) (cp : 0 ≤ C)
    (transfer : ∀ v, RowBounded (M u) v → ContinuousOn (b.correction v) modeBall →
      B*(∫ x in closedBall (0:C2) r, ‖b.correction v x‖^2 ∂windowHaar) ≤
      C*∫ y, criticalWeight (R^8) y * (M u).variationDensity v y ∂flatMeasure) :
    B*(∫ x in closedBall (0:C2) r, ‖Y b x‖^2 ∂windowHaar) ≤
      C*720*(∫ y, rowWeight D k R y * g y ∂flatMeasure) := by
  classical
  obtain ⟨L,lp,hL⟩ := a.symbol_bound c
  let K := closedBall (0:C2) r
  have hk : IsCompact K := isCompact_closedBall _ _
  have sub : K ⊆ modeBall := closedBall_subset_ball hr.2
  apply field_mass_limit (m:=windowHaar.real K) (L:=L) (N:=∫ y, rowWeight D k R y ∂flatMeasure)
  intro η ep
  have hs : ∀ t ∈ insert b c.sites, CommonSite M S t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with e|e
    · exact e.symm ▸ act
    · exact c.active _ e
  obtain ⟨v,hv,approx⟩ := hy u hu _ hs (max r c.radius)
    ⟨hr.1.trans_le (le_max_left _ _),max_lt hr.2 c.valid.2⟩ η ep
  have bd (y : Resolved) (j : Fin 3) :
      ‖(c.site y).linearRow (M u) (A u) (correctionOrbit T u) v ((c.site y).coord y) j‖^2 ≤
      2*g y + 2*(L*η)^2 := by
    let t := c.site y
    let x := t.coord y
    have ht := c.used y
    have hx := c.inside y
    have small := (approx t (Finset.mem_insert_of_mem ht)).2 x
      (closedBall_subset_closedBall (le_max_right _ _) hx)
    let Q := siteSymbol M A T u t x
    have e : Q (t.correction v x) = Q (t.correction v x - Y t x) + Q (Y t x) := by
      rw [map_sub,sub_add_cancel]
    have m : ‖Q (t.correction v x)‖ ≤ L*η + ‖Q (Y t x)‖ := by
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add ((Q.le_opNorm _).trans
        (mul_le_mul (hL u hu t ht x hx) small (norm_nonneg _) lp)) le_rfl)
    have z := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans m) 2
    have w : ‖Q (Y t x)‖^2 ≤ g y := src y
    have l : ‖Q (t.correction v x) j‖^2 ≤ 2*g y + 2*(L*η)^2 := by
      nlinarith only [z,w,sq_nonneg (L*η-‖Q (Y t x)‖)]
    unfold Q siteSymbol at l
    rw [coupledSymbol_apply] at l
    exact l
  obtain ⟨cv,err⟩ := approx b (Finset.mem_insert_self _ _)
  have le := sol.critical_chart real det hn rp kp hd reg sm tiny hv (b:=c.site)
    (fun y => ⟨c.reg y,c.active _ (c.used y) u hu⟩)
    ((gi.const_mul 2).add (integrable_const (2*(L*η)^2))) bd
  simp only [Pi.add_apply] at le
  rw [weighted_source_error (rowWeight_cont D k rp) gi] at le
  have vi : IntegrableOn (fun x => ‖b.correction v x‖^2) K windowHaar := ((cv.mono sub).norm.pow 2).integrableOn_compact hk (μ:=windowHaar)
  have yi := ((ct.mono sub).norm.pow 2).integrableOn_compact hk (μ:=windowHaar)
  have ci : IntegrableOn (fun _ => 2*η^2) K windowHaar := integrableOn_const hk.measure_lt_top.ne
  have step : (∫ x in K, ‖Y b x‖^2 ∂windowHaar) ≤
      ∫ x in K, 2*η^2 + 2*‖b.correction v x‖^2 ∂windowHaar := by
    apply setIntegral_mono_on yi (ci.add (vi.const_mul 2)) hk.measurableSet
    intro x hx
    have e := err x (closedBall_subset_closedBall (le_max_left _ _) hx)
    have h := (norm_le_norm_sub_add (Y b x) (b.correction v x))
    rw [norm_sub_rev] at h
    have f := pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add_left e _)) 2
    change ‖Y b x‖^2 ≤ 2*η^2 + 2*‖b.correction v x‖^2
    nlinarith only [f,sq_nonneg (η-‖b.correction v x‖)]
  rw [integral_add ci (vi.const_mul 2),setIntegral_const,smul_eq_mul,integral_const_mul] at step
  have z := (transfer v hv cv).trans (mul_le_mul_of_nonneg_left le cp)
  have l := mul_le_mul_of_nonneg_left step bp
  linarith only [l,z]

end Ricci5.Kummer.Forms.IndependentMarking
