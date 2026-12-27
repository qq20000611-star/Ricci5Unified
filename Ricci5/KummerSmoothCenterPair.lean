import Ricci5.KummerAdditiveJetOverlap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Construct the transition through a prescribed centre with full
smoothness, keeping the same one-form identity on a neighbourhood. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change
local notation "∞" => (⊤ : ℕ∞)

private theorem smooth_site_inverse {φ : E → C2} {x : E} (sm : ContDiffAt ℝ (⊤ : ℕ∞) φ x)
    (bij : Function.Bijective (fderiv ℝ φ x)) :
    ∃ F : C2 → E, F (φ x) = x ∧ ContDiffAt ℝ ∞ F (φ x) ∧
      (∀ᶠ w in 𝓝 (φ x), φ (F w) = w) := by
  let D := (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap bij).toContinuousLinearEquiv
  have h := sm
  have nz : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have d : HasFDerivAt φ (D : E →L[ℝ] C2) x := (h.differentiableAt nz).hasFDerivAt
  let e := h.toOpenPartialHomeomorph φ d nz
  have mem : φ x ∈ e.target := h.image_mem_toOpenPartialHomeomorph_target d nz
  refine ⟨h.localInverse d nz, h.localInverse_apply_image d nz, h.to_localInverse d nz, ?_⟩
  filter_upwards [e.open_target.mem_nhds mem] with w hw
  exact e.right_inv hw

private theorem smooth_site_map {Q : BackgroundScale} {g h : R → Mat} {u v : OneForm → R → R} {x y : R}
    (s : RoughSite Q g u x) (t : RoughSite Q h v y)
    (p : s.index.domain) (q : t.index.domain)
    (hp : s.param x = p.val) (hq : t.param y = q.val)
    (eq : t.index.param q = s.index.param p) :
    ∃ F : R → R, F x = y ∧ ContDiffAt ℝ ∞ F x ∧
      (∀ᶠ z in 𝓝 x, t.param (F z) =
        (@ChartIndex.chart _ t.index ⟨q⟩ ∘ (@ChartIndex.chart _ s.index ⟨p⟩).symm) (s.param z) ∧
        (@ChartIndex.chart _ s.index ⟨p⟩).symm (s.param z) ∈ (@ChartIndex.chart _ t.index ⟨q⟩).source) := by
  let _ : Nonempty s.index.domain := ⟨p⟩
  let _ : Nonempty t.index.domain := ⟨q⟩
  let H := t.index.chart ∘ s.index.chart.symm
  have hx : s.param x ∈ s.index.chart.target := by
    rw [hp, s.index.chart_target]
    exact p.property
  have overlap : s.index.chart.symm (s.param x) ∈ t.index.chart.source := by
    rw [hp, s.index.chart_symm_param p, ← eq]
    exact t.index.param_mem_source q
  have hit : H (s.param x) = t.param y := by
    unfold H
    rw [Function.comp_apply, hp, s.index.chart_symm_param p, ← eq, t.index.chart_param, hq]
  have dh : ContDiffAt ℝ ∞ H (s.param x) :=
    ((indexed_chart_change s.index t.index hx overlap).restrict_scalars ℝ).of_le le_top
  have ds : ContDiffAt ℝ ∞ s.param x := s.smooth.self_of_nhds
  have dhs := dh.comp x ds
  obtain ⟨G, inv, dg, back⟩ := smooth_site_inverse t.smooth.self_of_nhds t.bij
  have dg' : ContDiffAt ℝ ∞ G ((H ∘ s.param) x) := by rw [Function.comp_apply, hit]; exact dg
  refine ⟨G ∘ (H ∘ s.param), by rw [Function.comp_apply, Function.comp_apply, hit, inv], dg'.comp x dhs, ?_⟩
  have near : Tendsto (H ∘ s.param) (𝓝 x) (𝓝 (t.param y)) := by
    rw [← hit]
    exact dhs.continuousAt
  have c := (s.index.chart.symm.continuousAt hx).comp ds.continuousAt
  filter_upwards [near.eventually back, c.preimage_mem_nhds
    (t.index.chart.open_source.mem_nhds overlap)] with z hz inside
  exact ⟨hz,inside⟩

set_option maxHeartbeats 1000000 in
private theorem smooth_site_pair {Q : BackgroundScale} {g h : R → Mat} {u v : OneForm → R → R} {x y : R}
    (s : RoughSite Q g u x) (t : RoughSite Q h v y)
    (p : s.index.domain) (q : t.index.domain) (hp : s.param x = p.val)
    (hq : t.param y = q.val) (eq : t.index.param q = s.index.param p) :
    ∃ F : E → E, F x = y ∧ ContDiffAt ℝ ∞ F x ∧
      ∀ᶠ z in 𝓝 x, ∀ f w, u f z ⬝ᵥ w = v f (F z) ⬝ᵥ fderiv ℝ F z w := by
  obtain ⟨F,hit,sm,law⟩ := smooth_site_map s t p q hp hq eq
  have ct : Tendsto F (𝓝 x) (𝓝 y) := hit ▸ sm.continuousAt
  let _ : Nonempty s.index.domain := ⟨p⟩
  let _ : Nonempty t.index.domain := ⟨q⟩
  refine ⟨F,hit,sm,?_⟩
  filter_upwards [s.data,ct.eventually t.data,s.smooth,ct.eventually t.smooth,
    (sm.of_le (m:=3) (by simp)).eventually (by norm_num),eventually_eventually_nhds.mpr law] with z ds dt cs cT dF around
  obtain ⟨a,ha,_,ua⟩ := ds
  obtain ⟨b,hb,_,ub⟩ := dt
  have hsite := around.self_of_nhds
  have meet : t.index.param b = s.index.param a := by
    have inside : s.index.chart.symm (s.param z) ∈ t.index.chart.source := hsite.2
    have shift : t.index.chart (s.index.chart.symm (s.param z)) = b.val :=
      hsite.1.symm.trans hb
    have j := t.index.chart.left_inv inside
    rw [shift,ha,s.index.chart_symm_param a,t.index.chart_symm_param b] at j
    exact j
  have df := dF.differentiableAt (by norm_num)
  have pair := site_tangent a b meet ha (cs.differentiableAt (by simp))
    (cT.differentiableAt (by simp)) df (around.mono fun _ w => w.1)
  intro f w
  have l := ua f (coord.symm w)
  have r := ub f (coord.symm (fderiv ℝ F z w))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at l r
  exact l.trans ((pair (fun m Y => (f m Y).re) w).trans r.symm)

theorem smooth_center_pair {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ : ℝ}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    ∃ z F, F x = (p z).center ∧ PatchPair P p y z F x ∧
      ContDiffAt ℝ ∞ F x ∧ IsUnit (jac F x).det := by
  have ref (z : Resolved) (v : E) (hv : v ∈ ball (p z).center δ) :
      LocalMetric.RegularAt (areaPath P p 1 z) v := by
    rw [areaPath_one]
    exact (valid z).regular (ball_subset_closedBall hv)
  obtain ⟨s⟩ := area_site (capScaleChange_S P 1) (valid y) hx (ref y x hx).positive
  obtain ⟨a,ha,_⟩ := s.data.self_of_nhds
  let z := s.index.param a
  have hz : (p z).center ∈ ball (p z).center δ := mem_ball_self hd
  obtain ⟨t⟩ := area_site (capScaleChange_S P 1) (valid z) hz (ref z _ hz).positive
  obtain ⟨q,hq,_⟩ := t.data.self_of_nhds
  have meet : t.index.param q = z := center_site_eq (valid z) hd (site_read_point t q hq)
  obtain ⟨F,hit,smooth,pair⟩ := smooth_site_pair s t a q ha hq meet

  refine ⟨z,F,hit,⟨smooth.of_le (by simp),pair⟩,smooth,?_⟩
  have inside : F x ∈ ball (p z).center δ := by rw [hit]; exact hz
  obtain ⟨t'⟩ := area_site (capScaleChange_S P 1) (valid z) inside (ref z _ inside).positive
  have e := site_metric_of_pairs s t' (smooth.differentiableAt (by simp)) pair.self_of_nhds
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply ((ref y x hx).at_point.smul (sq_pos_of_pos (valid y).scale_pos)).det_pos.ne'
  unfold areaPath
  rw [e, Matrix.det_mul, h, mul_zero]

end Ricci5.Kummer.RealGeometry
