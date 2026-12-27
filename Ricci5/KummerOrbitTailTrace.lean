import Ricci5.KummerOrbitTailWeight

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
local instance instTailTraceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {A : Mat} {u : OrbitSeq} {g : GaugeMetric}
  {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}
  {a K q H J θ d D : ℝ} {W : ℕ → ℝ}

theorem ModeSite.pairing_size (s : ModeSite) (M : IndependentMarking) (V : Resolved → Two) :
    |M.modePairing V V (s.point 0)| ≤ 2 * bilinearSize axisCross * ‖s.read M V 0‖^2 := by
  rw [←s.scaled_pairing M V V (mem_ball_self (by norm_num)), ←axisCross_apply,abs_div]
  have low := s.area_bounds.1
  have pos : 0 < 2 * Complex.normSq s.i.areaCoefficient := by linarith
  rw [abs_of_pos pos, div_le_iff₀ pos]
  let U := s.read M V 0
  have cp := bilinearSize_nonneg axisCross
  have c := bilinearSize_bound axisCross U U
  rw [Real.norm_eq_abs] at c
  apply c.trans
  have e : 1 ≤ 2 * (2 * Complex.normSq s.i.areaCoefficient) := by linarith
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ bilinearSize axisCross * ‖U‖ * ‖U‖) e).trans_eq
    (by unfold U; ring)

def weightedTensorSq (M : IndependentMarking) (A : Mat) (u : OrbitSeq)
    (Q : Tip → GlobalModeForm) (a : ℝ) (b : Tip) (j : Fin 3)
    (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y)) (y : Resolved) :=
  radiusAt a y ^ 2 * ∑ i, ∑ k, (M.globalModeTensor A u (Q b) j y (E y i) (E y k))^2

theorem weightedTensorSq_nonneg (M : IndependentMarking) (A : Mat) (u : OrbitSeq)
    (Q : Tip → GlobalModeForm) (a : ℝ) (b : Tip) (j : Fin 3)
    (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y)) (y : Resolved) :
    0 ≤ M.weightedTensorSq A u Q a b j E y := by
  unfold weightedTensorSq
  positivity

theorem GlobalModeData.weighted_trace (data : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q H J u) (m : M.ModeIntegrals A u P Q)
    (b : Tip) (j : Fin 3) (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y))
    (he : ∀ y, M.MetricBasis A u y (E y)) :
    M.weightedTensorSq A u Q a b j E =ᵐ[flatMeasure] fun y =>
      radiusAt a y ^ 2 * (-4 * M.modePairing (M.inAtlas (Q b)) (M.inAtlas (Q b)) y) := by
  filter_upwards [data.trace_ae sol b b j j,(data.projected b).in_frame] with y tr eq
  rw [Matrix.one_apply_eq,one_mul,data.tensor_trace m (b,j) (b,j) y (E y) (he y)] at tr
  simp only [weightedTensorSq,sq,modeFamily] at tr ⊢
  rw [tr,modePairing,modePairing,eq]

theorem TensorCover.pair_bound (cov : M.TensorCover A u Q a θ d D W)
    (al : a ≤ 1) {L : ℝ}
    (bd : ∀ z : ScaleChart d D, z.a ≤ 1 → ∀ b r, z.y ∈ tipTail b r →
      radiusAt z.a z.y ^ 2 * normalWeight z b ^ 2 ≤ z.a^4 * tailEnvelope L z.a r z.y)
    (b : Tip) (r : ℝ) (y : Resolved) (hy : y ∈ tipTail b r) :
    radiusAt a y ^ 2 * (-4 * M.modePairing (M.inAtlas (Q b)) (M.inAtlas (Q b)) y) ≤
      (8*bilinearSize axisCross*(W 0)^2) * a^4 * tailEnvelope L a r y := by
  obtain ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,z,_,_,ea,ey,_,_,_,_,_,est⟩ := cov y
  have wt := bd z (ea ▸ al) b r (ey ▸ hy)
  rw [ea,ey] at wt
  let V := M.inAtlas (Q b)
  have n : ‖z.site.read M V 0‖ ≤ W 0 * normalWeight z b := by
    simpa only [norm_iteratedFDeriv_zero] using
      ((est b 0).1 0 le_rfl 0 (mem_ball_self (by norm_num))).1
  have p := z.site.pairing_size M V
  rw [z.site_zero,ey] at p
  have cp := bilinearSize_nonneg axisCross
  have e : -4 * M.modePairing V V y ≤ 8*bilinearSize axisCross * (W 0 * normalWeight z b)^2 := by
    have k := (neg_le_abs _).trans (p.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n 2) (by positivity)))
    linarith only [k]
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg (radiusAt a y))).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_left wt
    (by positivity : 0 ≤ 8*bilinearSize axisCross*(W 0)^2)).trans_eq (by ring))
  exact le_of_eq (by ring)


theorem GlobalModeData.weighted_integrable (data : M.GlobalModeData A u g X P Q)
    (m : M.ModeIntegrals A u P Q) (a : ℝ) (b : Tip) (j : Fin 3)
    (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y))
    (he : ∀ y, M.MetricBasis A u y (E y)) :
    Integrable (M.weightedTensorSq A u Q a b j E) flatMeasure := by
  have c : Continuous (fun y => radiusAt a y ^ 2) :=
    ((fourth_continuous a).rpow_const (fun _ => Or.inr (by norm_num))).pow 2
  obtain ⟨C,bC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have i := (m.trace b b j j).1.bdd_mul c.aestronglyMeasurable
    (ae_of_all _ fun y => bC y (mem_univ y))
  apply i.congr
  filter_upwards with y
  change _ * M.modeTrace A u (Q b) (Q b) j j y = _
  rw [data.tensor_trace m (b,j) (b,j) y (E y) (he y)]
  simp only [weightedTensorSq,modeFamily,sq]

def tensorTailMass (M : IndependentMarking) (A : Mat) (u : OrbitSeq)
    (Q : Tip → GlobalModeForm) (a : ℝ) (b : Tip) (j : Fin 3)
    (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y)) (r : ℝ) :=
  ∫ y in tipTail b r, M.weightedTensorSq A u Q a b j E y ∂kummerVolume

theorem tensor_tail_mass (d D : ℝ) (W : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : IndependentMarking} {A : Mat} {u : OrbitSeq} {g : GaugeMetric}
      {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm} {a K q H J θ : ℝ},
      a ∈ Ioc (0:ℝ) 1 → M.PointwiseSolution A a K q H J u →
      M.GlobalModeData A u g X P Q → M.ModeIntegrals A u P Q → M.TensorCover A u Q a θ d D W →
      ∀ b j (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y)), (∀ y, M.MetricBasis A u y (E y)) →
      ∀ r : ℝ, 0 < r → M.tensorTailMass A u Q a b j E r ≤ C * a^4 * (1/r^2 + 1) := by
  obtain ⟨L,lp,bd⟩ := tailEnvelope_bound d D
  obtain ⟨U,up,est⟩ := tailEnvelope_integral lp
  let B := 8 * bilinearSize axisCross * (W 0)^2
  have bp : 0 ≤ B := by have := bilinearSize_nonneg axisCross; unfold B; positivity
  refine ⟨B*U/2,by positivity,?_⟩
  intro M A u g X P Q a K q H J θ ha sol data m cov b j E he r hr
  have i := (data.weighted_integrable m a b j E he).indicator (tipTail_meas b r)
  obtain ⟨it,h⟩ := est a ha r hr
  have nn : 0 ≤ B*a^4 := by positivity
  have le : (tipTail b r).indicator (M.weightedTensorSq A u Q a b j E) ≤ᵐ[flatMeasure]
      fun y => B * a^4 * tailEnvelope L a r y := by
    filter_upwards [data.weighted_trace sol m b j E he] with y eq
    by_cases hy : y ∈ tipTail b r
    · rw [indicator_of_mem hy,eq]
      exact cov.pair_bound ha.2 bd b r y hy
    rw [indicator_of_notMem hy]
    exact mul_nonneg nn (tailEnvelope_nonneg lp _ _ _)
  rw [tensorTailMass,←integral_indicator (tipTail_meas b r),kummerVolume_integral]
  apply (div_le_div_of_nonneg_right (integral_mono_ae i (it.const_mul (B*a^4)) le)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [integral_const_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h nn)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
