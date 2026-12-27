import Ricci5.KummerAreaDescent
import Ricci5.KummerSitePairs

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Raising a one-form in a pair of normalized Kummer charts. The same
coordinate map works at every parameter for which both area metrics
are positive; its construction uses only the reference background. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change

theorem raised_pullback {g G J : Square} {w v : E} {d : ℝ} (hd : 0 < d)
    (hu : IsUnit J.det) (metric : g = d • (Jᵀ * G * J)) (form : w = d • (Jᵀ *ᵥ v)) :
    J *ᵥ (g⁻¹ *ᵥ w) = G⁻¹ *ᵥ v := by
  let A := d • Jᵀ
  have ha : IsUnit A.det := by
    simp only [A, Matrix.det_smul, Matrix.det_transpose]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hd.ne')).mul hu
  have eg : g = A * G * J := by rw [metric]; simp only [A, Matrix.smul_mul]
  have ew : w = A *ᵥ v := by rw [form]; simp only [A, Matrix.smul_mulVec]
  rw [eg, ew, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ha, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]

theorem raised_weight {g G J : Square} {w v : E} {r ν : ℝ} (hr : 0 < r)
    (hu : IsUnit J.det) (metric : r^2 • g = Jᵀ * G * J)
    (form : w = r^(ν-1) • (Jᵀ *ᵥ v)) :
    J *ᵥ (g⁻¹ *ᵥ w) = r^(ν+1) • (G⁻¹ *ᵥ v) := by
  rw [← Matrix.mulVec_smul]
  refine raised_pullback (inv_pos.mpr (sq_pos_of_pos hr)) hu ?_ ?_
  · rw [← metric, inv_smul_smul₀ (pow_ne_zero 2 hr.ne')]
  · rw [form, Matrix.mulVec_smul, smul_smul, show ν+1=2+(ν-1) by ring,
        Real.rpow_add hr, Real.rpow_two, inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]


variable {P : BackgroundScale} {δ b : ℝ} {A B : SchauderPatch}
  {y z : Resolved} {x : E} {F : E → E}

set_option maxHeartbeats 1000000 in
theorem area_vector_pair
    (va : A.valid P y δ) (vb : B.valid P z δ)
    (hx : x ∈ ball A.center δ) (hy : F x ∈ ball B.center δ)
    (ra : LocalMetric.RegularAt (areaMatrix P (capScaleChange P b) A) x)
    (rb : LocalMetric.RegularAt (areaMatrix P (capScaleChange P b) B) (F x))
    (df : DifferentiableAt ℝ F x)
    (pair : ∀ f v, A.read P 1 f x ⬝ᵥ v = B.read P 1 f (F x) ⬝ᵥ fderiv ℝ F x v)
    (ν : ℝ) (f : OneForm) :
    jac F x *ᵥ ((areaMatrix P (capScaleChange P b) A x)⁻¹ *ᵥ A.read P ν f x) =
      (A.scale P / B.scale P)^(ν+1) •
        ((areaMatrix P (capScaleChange P b) B (F x))⁻¹ *ᵥ B.read P ν f (F x)) := by
  have ha := va.scale_pos
  have hb := vb.scale_pos
  obtain ⟨s⟩ := area_site (capScaleChange_S P b) va hx ra.positive
  obtain ⟨t⟩ := area_site (capScaleChange_S P b) vb hy rb.positive
  have e := site_metric_of_pairs s t df pair
  have hu : IsUnit (jac F x).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply (ra.at_point.smul (sq_pos_of_pos ha)).det_pos.ne'
    rw [e, Matrix.det_mul, h, mul_zero]
  refine raised_weight (div_pos ha hb) hu ?_ ?_
  · rw [Matrix.mul_smul, Matrix.smul_mul] at e
    rw [div_pow, div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ (pow_ne_zero 2 hb.ne')]
  · have weight (C : SchauderPatch) (hc : 0 < C.scale P) (z : E) :
        C.read P ν f z = (C.scale P)^(ν-1) • C.read P 1 f z := by
      rw [SchauderPatch.read_as_smul, SchauderPatch.read_as_smul, smul_smul,
        ← Real.rpow_add hc, sub_add_cancel]
    rw [weight A ha x, form_of_pair df (pair f), weight B hb (F x),
      Matrix.mulVec_smul, smul_smul, Real.div_rpow ha.le hb.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne']

theorem area_vector_normalized
    (va : A.valid P y δ) (vb : B.valid P z δ)
    (hx : x ∈ ball A.center δ) (hy : F x ∈ ball B.center δ)
    (ra : LocalMetric.RegularAt (areaMatrix P (capScaleChange P b) A) x)
    (rb : LocalMetric.RegularAt (areaMatrix P (capScaleChange P b) B) (F x))
    (df : DifferentiableAt ℝ F x)
    (pair : ∀ f v, A.read P 1 f x ⬝ᵥ v = B.read P 1 f (F x) ⬝ᵥ fderiv ℝ F x v)
    (ν : ℝ) (f : OneForm) :
    jac F x *ᵥ ((areaMatrix P (capScaleChange P b) A x)⁻¹ *ᵥ
        (((A.scale P)^(ν+1))⁻¹ • A.read P ν f x)) =
      (areaMatrix P (capScaleChange P b) B (F x))⁻¹ *ᵥ
        (((B.scale P)^(ν+1))⁻¹ • B.read P ν f (F x)) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    area_vector_pair va vb hx hy ra rb df pair ν f, smul_smul,
    Real.div_rpow va.scale_pos.le vb.scale_pos.le, div_eq_mul_inv,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos va.scale_pos _).ne']


/- A single germ from the reference atlas transports the raised vectors
for an arbitrary family of regular area parameters and for all test forms. -/
set_option maxHeartbeats 1500000 in
theorem area_vector_change {p : Resolved → SchauderPatch} {S : Set ℝ}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (reg : ∀ c ∈ S, ∀ y, ∀ x ∈ ball (p y).center δ, LocalMetric.RegularAt (areaPath P p c y) x)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    ∃ (z : Resolved) (F : E → E), F x = (p z).center ∧ ContDiffAt ℝ 3 F x ∧
      (∀ᶠ u in 𝓝 x, ∀ f v, (p y).read P 1 f u ⬝ᵥ v =
        (p z).read P 1 f (F u) ⬝ᵥ fderiv ℝ F u v) ∧
      ∀ᶠ u in 𝓝 x, ∀ c ∈ S, ∀ (ν : ℝ) (f : OneForm),
        jac F u *ᵥ ((areaPath P p c y u)⁻¹ *ᵥ
          ((((p y).scale P)^(ν+1))⁻¹ • (p y).read P ν f u)) =
        (areaPath P p c z (F u))⁻¹ *ᵥ
          ((((p z).scale P)^(ν+1))⁻¹ • (p z).read P ν f (F u)) := by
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
  obtain ⟨F,hit,smooth,pair⟩ := site_pair_transition s t a q ha hq meet
  have inside : F x ∈ ball (p z).center δ := by rw [hit]; exact hz
  refine ⟨z,F,hit,smooth,pair,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx, smooth.continuousAt.eventually
    (isOpen_ball.mem_nhds inside), smooth.eventually (by norm_num), pair] with u hu hv df e
  intro c hc ν f
  exact area_vector_normalized (valid y) (valid z) hu hv (reg c hc y u hu)
    (reg c hc z _ hv) (df.differentiableAt (by norm_num)) e ν f

end Ricci5.Kummer.RealGeometry
