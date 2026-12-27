import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCommonScaleInput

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
local instance instCommonScaleLowTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst

theorem common_scale_orbit {c θ : ℝ} (hc : 0 < c) (ht : 0 < θ)
    (C K Z : ℝ) {L : ℝ} (lp : 0 ≤ L) :
    ∃ U ε : ℝ, 0 ≤ U ∧ 0 < ε ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) → ∀ u : Labels, ‖u‖ ≤ c/4 →
    ∀ {P s H τ J B F W Y N T m D} (z : ScaleChart m D),
    z.M.NaturalSolution P s p u R K L H τ J B Z F W Y N T →
    z.a = R^8 → z.width θ → ∀ n, SmoothWindow
      (chartTriple z.i z.o z.r z.t (T^[n+1] originTriple)) (U * localError (R^8) z.y) := by
  obtain ⟨V,ε,_,ep,src⟩ := natural_cap_sources hc C
  obtain ⟨η,hp,reg⟩ := relative_critical_region hc C K
  obtain ⟨G,gp,crit⟩ := uniform_iterate_critical (2*(C+c/4)) K (coreFactor_pos hc)
    (show 1 ≤ shiftFactor c C from le_max_left _ _)
  obtain ⟨H₀,σ,hn₀,sp,cap⟩ := common_cap_orbit Z V K G gp (θ:=1/64) ⟨by norm_num,le_rfl⟩
  obtain ⟨A,ap,win⟩ := window_regular_prefix
  obtain ⟨δ,dp,bd⟩ := win K
  obtain ⟨_,ρ,_,rp,far⟩ := fixed_outer_windows
  let F₀ := A * (4*(4*L))
  have fp : 0 ≤ F₀ := by unfold F₀; positivity
  refine ⟨max H₀ (F₀/θ^4),min ε (min η (min σ (min δ (min ρ 1)))),
    le_max_of_le_left hn₀,by positivity,?_⟩
  intro R hr p band u hu P s H τ J B F W Y N T m D z sol za wide n
  obtain ⟨re,rh,rs,rd,rr,ro⟩ : R < ε ∧ R < η ∧ R < σ ∧ R < δ ∧ R < ρ ∧ R < 1 := by
    simpa only [lt_min_iff] using hr.2
  have ra := pow_le_of_le_one hr.1.le ro.le (by decide : (8:ℕ) ≠ 0)
  have ha := pow_pos hr.1 8
  obtain ⟨_,h,det,hn,q,step,stay,_,_,pt,_,_,fr,_⟩ := sol
  have law := fun α => (step α (T α)).mp rfl
  have sh := (reg R ⟨hr.1,rh⟩).2.2 p band u hu _ _ h
  have mass := crit R ⟨hr.1,ro.le⟩ p u s _ h
    (fun b => (relative_magnitude_strip band hu b).2) det sh _ hn _ _ law stay
  have co := cap _ ⟨ha,ra.trans_lt rs⟩ _ h det hn law stay mass fr
    (src R ⟨hr.1,re⟩ p band u hu _ h det hn)
  rcases z with ⟨M,p',s',A',_,_,_,a,_,_,y,i,inst,o,r,t,eq,pr,pt',dom,geom⟩
  change a = R^8 at za
  subst a
  change θ^4 * radiusAt (R^8) y ^ 4 ≤ (r*t)^2 at wide
  change SmoothWindow (chartTriple i o r t (T^[n+1] originTriple))
    (max H₀ (F₀/θ^4) * localError (R^8) y)
  cases i with
  | cap b j =>
    obtain ⟨_,ho,hs,er,et⟩ := geom
    let v : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    have e : chartParam b j v = y := ((ChartIndex.cap b j).chart_symm_param v).symm.trans eq
    have k := co b j v ho hs (n+1)
    rw [e] at k
    rw [er,et]
    exact k.enlarge (mul_le_mul_of_nonneg_right (le_max_left _ _) (localError_size ha y).1)
  | window w =>
    obtain ⟨hy,et⟩ := geom
    subst t
    have low := (far R ⟨hr.1,rr⟩ M y hy).1
    have dp' : 0 ≤ 4*(L*R^60) := by positivity
    have k := bd _ ⟨ha,ra.trans_lt rd⟩ M h det hn law (n+1) (fun j _ => stay j)
      _ (mul_nonneg (by norm_num) dp') (fun j _ => pt.orbit_gap h ⟨by positivity,by linarith⟩ dp' j)
      w o pr dom
    apply k.enlarge
    rw [show A*(4*(4*(L*R^60))) = F₀ * R^60 by unfold F₀;ring]
    have le : (θ * radiusAt (R^8) y)^4 ≤ r^4 := by
      rw [mul_pow]
      exact wide.trans_eq (by ring)
    have tr := mul_pos ht (hr.1.trans_le low)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) le).trans
      ((window_local_error hr.1 ht fp y low).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (localError_size ha y).1))


/-- This bound is valid after the chart has been chosen independently of the parameter. -/
theorem common_scale_low {c θ : ℝ} (hc : 0 < c) (ht : 0 < θ)
    (C K Z : ℝ) {L : ℝ} (lp : 0 ≤ L) :
    ∃ U ε : ℝ, 0 ≤ U ∧ 0 < ε ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) → ∀ u : Labels, ‖u‖ ≤ c/4 →
    ∀ {P s H τ J B F W Y N T m D} (z : ScaleChart m D),
    z.M.NaturalSolution P s p u R K L H τ J B Z F W Y N T →
    z.a = R^8 → z.width θ →
    SpatialBound (z.site.correction (fun n => T^[n] originTriple)) (U * z.weight) := by
  obtain ⟨J,ε,jp,ep,h⟩ := common_scale_orbit hc ht C K Z lp
  obtain ⟨W,wp,bd⟩ := quantitative_patch
  refine ⟨Real.sqrt (W*J),ε,Real.sqrt_nonneg _,ep,?_⟩
  intro R hr p band u hu P s H τ J' B F W' Y N T m D z sol za wide
  have b := h R hr p band u hu z sol za wide
  obtain ⟨_,_,_,_,_,_,_,_,_,pt,_⟩ := sol
  have a := bd z.M z.i z.o z.r z.t _ z.dom _ pt.convergence b
  have ap := pow_pos hr.1 8
  have pos : 0 < errorSize (R^8) := Real.rpow_pos_of_pos ap _
  rw [← mul_assoc,Real.sqrt_mul (mul_nonneg wp.le jp),localError,Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq pos.le,Real.sqrt_sq (physicalWeight_pos ap z.y).le] at a
  rw [ScaleChart.weight,za]
  exact a

/-- Change the marked solution at a fixed chart without changing its coordinates. -/
def ScaleChart.reframe {m D : ℝ} (z : ScaleChart m D)
    {M : IndependentMarking} {p : Labels} {s : Tip → Bool} {A : Mat}
    (atlas : z.M.atlas = M.atlas) (h : M.Realizes p s) (det : M.densityClose)
    (hn : A * intersection p * Aᵀ = 1)
    (strip : ∀ b, (M.tip b).scale.a ∈ Icc (m*z.a) (D*z.a)) : ScaleChart m D :=
  ⟨M,p,s,A,h,det,hn,z.a,z.ha,strip,z.y,z.i,z.inst,z.o,z.r,z.t,z.eq,z.rp,z.tp,by
    have d := z.dom
    unfold zoomDomain activeChart at d ⊢
    rwa [← atlas],by
    rcases z with ⟨_,_,_,_,_,_,_,_,_,_,_,i,_,_,_,_,_,_,_,_,geom⟩
    cases i <;> exact geom⟩

end Ricci5.Kummer.Forms.IndependentMarking
