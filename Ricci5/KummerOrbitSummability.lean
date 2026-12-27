import Ricci5.KummerOrbitCoercivity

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



theorem weighted_gap_ae (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (u : ℕ → SmoothPotentialTriple) {q D : ℝ}
    (hq : 0 ≤ q) (sq : q < 1/16)
    (step : ∀ n, M.energyGap (u (n+1)) (u n) ≤ q^n * D) :
    ∀ᵐ y ∂flatMeasure, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      4^n * M.tripleEnergy ((u (n+1)).val - (u n).val) y ≤ B := by
  let f (n : ℕ) (y : Resolved) := 4^n * M.tripleEnergy ((u (n+1)).val - (u n).val) y
  have ni (n y) : 0 ≤ f n y :=
    mul_nonneg (by positivity) (M.tripleEnergy_nonneg h _ _)
  have hi (n) : Integrable (f n) flatMeasure :=
    (M.energyGap_integrable h (u (n+1)) (u n)).const_mul _
  have nn (n) : 0 ≤ ∫ y, f n y ∂flatMeasure := integral_nonneg (ni n)
  have sm : Summable (fun n => ∫ y, f n y ∂flatMeasure) := by
    apply Summable.of_nonneg_of_le nn _ ((summable_geometric_of_lt_one
      (show 0 ≤ 4*q by positivity) (by linarith only [sq])).mul_right D)
    intro n
    simp only [f,integral_const_mul,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (step n) (by positivity)
  let g (n : ℕ) (y : Resolved) := ENNReal.ofReal (f n y)
  have gm (n) : AEMeasurable (g n) flatMeasure := (hi n).aemeasurable.ennreal_ofReal
  have top : ∀ᵐ y ∂flatMeasure, (∑' n, g n y) < ⊤ := by
    apply ae_lt_top' (AEMeasurable.tsum gm)
    rw [lintegral_tsum gm]
    have eq (n) : ∫⁻ y, g n y ∂flatMeasure = ENNReal.ofReal (∫ y, f n y ∂flatMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (ni n))).symm
    simp_rw [eq]
    rw [←ENNReal.ofReal_tsum_of_nonneg nn sm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [top] with y hy
  refine ⟨_,ENNReal.toReal_nonneg (a:=∑' n, g n y),fun n => ?_⟩
  change f n y ≤ _
  rw [←ENNReal.toReal_ofReal (ni n y)]
  exact ENNReal.toReal_mono hy.ne (ENNReal.le_tsum (f:=fun i => g i y) n)

theorem frame_coercivity (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) :
    ∃ C : ℝ, 0 < C ∧ ∀ b a : SmoothPotentialTriple, ∀ i,
      ‖frameExact b (M.atlas.frame y) i - frameExact a (M.atlas.frame y) i‖^2 ≤
        C * M.tripleEnergy (b.val - a.val) y := by
  let F := M.atlas.frame y
  let d := Complex.normSq F.index.areaCoefficient
  have dp : 0 < d :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (fun e => area_nonzero F.index (by change 2*d = 0; rw [←e,mul_zero]))
  obtain ⟨C,cp,bd⟩ := split_coercivity _ (M.markedPlane_positive F.index F.parameter.val)
  refine ⟨C*d,mul_pos cp dp,?_⟩
  intro b a i
  let w := (b.val-a.val) i
  have le : M.exactEnergy w y ≤ M.tripleEnergy (b.val - a.val) y :=
    Finset.single_le_sum (f:=fun j => M.exactEnergy ((b.val-a.val) j) y)
      (fun j _ => M.exactEnergy_nonneg h _ _) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (mul_pos cp dp).le)
  have eq : frameExact b F i - frameExact a F i = M.positivePart w y + M.negativePart w y := by
    unfold frameExact
    rw [←exactTest_sub_frame (b.property i) (a.property i) F]
    change _ = M.positivePart w y + (_ - M.positivePart w y)
    rw [add_sub_cancel]
    rfl
  rw [eq,exactEnergy,M.positiveEnergy_eq h,negativeEnergy,←add_div,mul_assoc,
    mul_div_cancel₀ _ dp.ne',←sub_eq_add_neg]
  exact bd (M.planeCoeff w y) _ (M.negativePart_orthogonal h w y)

end Ricci5.Kummer.Forms.IndependentMarking
