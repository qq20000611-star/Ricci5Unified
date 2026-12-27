import Ricci5.KummerCenteredCaps
import Ricci5.KummerPrescribedFrameJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The physical defect written entirely in the prescribed period coordinates.
There are no angular inverses in the coefficient matrices. -/
noncomputable section
open Set Filter Topology MeasureTheory Matrix Metric
open scoped Quaternion Manifold Matrix.Norms.Operator
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem prescribed_source (M : IndependentMarking) {a : ℝ} {p v u : Labels}
    {s : Tip → Bool} (h : M.Realizes (relativePeriod a p v) s)
    (reg : Regular (-(a^4),p+v)) (back : changeLabels (-(a^4)) (p+v) = p+u) :
    let A := normalizer a (p+v)
    ∀ y i j, M.axisGram A y i j - (1 : Mat) i j =
      a^4 * ∑ b, centeredCap (M.tip b).scale b y * ((p+u) b i * (p+u) b j) := by
  intro A y i j
  have eq := M.centered_axis h (M.realized_normalization h reg back).1 y
  have hits (b : Tip) : A *ᵥ relativePeriod a p v b = a^2 • (p+u) b := by
    change A *ᵥ (a^2 • (p+v) b) = _
    rw [Matrix.mulVec_smul,show A *ᵥ (p+v) b = (p+u) b from congrFun back b]
  change (M.axisGram A y - 1) i j = _
  change M.axisGram A y - 1 = ∑ b, centeredCap (M.tip b).scale b y •
    vecMulVec (A *ᵥ relativePeriod a p v b) (A *ᵥ relativePeriod a p v b) at eq
  simp only [eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hits,vecMulVec_apply,
    Pi.smul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem source_integral (M : IndependentMarking) (a : ℝ) (q : Labels) (i j : Fin 3) :
    let f := fun y => a^4 * ∑ b, centeredCap (M.tip b).scale b y * (q b i * q b j)
    Integrable f flatMeasure ∧ (∫ y, f y ∂flatMeasure) = 0 ∧
      (∫ y, |f y| ∂flatMeasure) ≤ a^4 * ∑ b, |q b i * q b j| := by
  intro f
  let g := fun (b : Tip) (y : Resolved) => centeredCap (M.tip b).scale b y * (q b i * q b j)
  have ig (b : Tip) (_ : b ∈ Finset.univ) : Integrable (g b) flatMeasure :=
    (centered_integral _ b).1.mul_const _
  have hi : Integrable f flatMeasure := (integrable_finsetSum _ ig).const_mul _
  refine ⟨hi,?_,?_⟩
  · change (∫ y, a^4 * ∑ b, g b y ∂flatMeasure) = 0
    rw [integral_const_mul,integral_finsetSum _ ig]
    simp only [g,integral_mul_const,(centered_integral _ _).2.1,zero_mul,Finset.sum_const_zero,mul_zero]
  · have ia (b : Tip) (hb : b ∈ Finset.univ) : Integrable (fun y => |g b y|) flatMeasure :=
      (ig b hb).abs
    have ap : 0 ≤ a^4 := by positivity
    have le (y) : |f y| ≤ a^4 * ∑ b, |g b y| := by
      rw [show f y = a^4 * ∑ b, g b y from rfl,abs_mul,abs_of_nonneg ap]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ap
    refine (integral_mono hi.abs ((integrable_finsetSum _ ia).const_mul _) le).trans ?_
    rw [integral_const_mul,integral_finsetSum _ ia]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) ap
    simp only [g,abs_mul,integral_mul_const]
    exact mul_le_of_le_one_left (by positivity) (centered_integral _ b).2.2

theorem prescribed_source_bound (M : IndependentMarking) {a : ℝ} {p v u : Labels}
    {s : Tip → Bool} (h : M.Realizes (relativePeriod a p v) s)
    (reg : Regular (-(a^4),p+v)) (back : changeLabels (-(a^4)) (p+v) = p+u) (i j : Fin 3) :
    let A := normalizer a (p+v)
    let f := fun y => M.axisGram A y i j - (1 : Mat) i j
    Integrable f flatMeasure ∧ (∫ y, f y ∂flatMeasure) = 0 ∧
      (∫ y, |f y| ∂flatMeasure) ≤ 16 * ‖p+u‖^2 * a^4 := by
  intro A f
  have e : f = fun y => a^4 * ∑ b, centeredCap (M.tip b).scale b y * ((p+u) b i * (p+u) b j) :=
    funext fun y => M.prescribed_source h reg back y i j
  rw [e]
  obtain ⟨hi,hz,le⟩ := M.source_integral a (p+u) i j
  refine ⟨hi,hz,le.trans ?_⟩
  have bound (b : Tip) (k : Fin 3) : |(p+u) b k| ≤ ‖p+u‖ :=
    (norm_le_pi_norm ((p+u) b) k).trans (norm_le_pi_norm _ b)
  have hs : (∑ b, |(p+u) b i * (p+u) b j|) ≤ ∑ _ : Tip, ‖p+u‖^2 := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul,sq]
    exact mul_le_mul (bound b _) (bound b _) (abs_nonneg _) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ a^4)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,card_tip,nsmul_eq_mul,Nat.cast_ofNat]
  ring

open private component_bound from Ricci5.KummerFramingEstimates
local notation "ω" => (⊤ : WithTop ℕ∞)

/-- A single uniform relative chart. Both the shift and normalization are
evaluated on the same family whose exceptional and wedge integrals are computed. -/
theorem prescribed_integrated_gram {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ (ε d : ℝ) (K : ℕ → ℝ), 0 < ε ∧ 0 < d ∧ (∀ n, 0 < K n) ∧
    ∀ a ∈ Ioo (0:ℝ) ε, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ v, (M v).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        v ∈ ball (0:Labels) d ∧ (M v).Realizes (relativePeriod a p v) s ∧
        Regular (-(a^4),p+v) ∧ changeLabels (-(a^4)) (p+v) = p+u ∧
        ContDiffAt ℝ ω (preimageShift a p) u ∧
        ContDiffAt ℝ ω (fun z => normalizer a (p + preimageShift a p z)) u ∧
        (∀ n, ‖iteratedFDeriv ℝ n (preimageShift a p - id) u‖ ≤ K n * a^4) ∧
        (∀ w ∈ ball (0:Labels) d, changeLabels (-(a^4)) (p+w) = p+u ↔ w = v) ∧
        (∀ n, ‖iteratedFDeriv ℝ n (fun z => normalizer a (p+preimageShift a p z) - 1) u‖ ≤
          K n * a^4 ∧ ‖iteratedFDeriv ℝ n
            (fun z => normalizer a (p+preimageShift a p z) - 1 - a^4 • leading (p+z)) u‖ ≤ K n * a^8) ∧
        (∀ y i j, (M v).axisGram A y i j - (1 : Mat) i j =
          a^4 * ∑ b, centeredCap ((M v).tip b).scale b y * ((p+u) b i * (p+u) b j)) ∧
        (∀ i j, (∫ y, |(M v).axisGram A y i j - (1 : Mat) i j| ∂flatMeasure) ≤
          16 * ‖p+u‖^2 * a^4) ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ i w, ContDiff ℝ (⊤ : ℕ∞) (bundled ((M v).field (axis (Aᵀ *ᵥ w)) i)) ∧
          extDeriv (bundled ((M v).field (axis (Aᵀ *ᵥ w)) i)) = 0) ∧
        (∀ i x, ∃ L : C2 ≃L[ℝ] C2, ∀ w : Period, w ≠ 0 →
          0 < pf ((M v).field (axis (Aᵀ *ᵥ w)) i x) (L ∘ oriented)) ∧
        (∀ b side i, (∫ z : ℂ, (M v).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        ∀ i j, Integrable (fun y => (M v).axisGram A y i j) flatMeasure ∧
          (∫ y, (M v).axisGram A y i j ∂flatMeasure) = (1 : Mat) i j := by
  obtain ⟨r,d,B,rp,dp,_,get⟩ := relative_periods hc hC
  obtain ⟨ε,K,ep,kp,solve⟩ := shifts (C:=C) dp
  obtain ⟨ρ,J,ρp,_,jets⟩ := prescribed_frame_jets (C+d)
  have small : ∀ᶠ a : ℝ in 𝓝 0, a^4 < ρ :=
    (continuous_id.pow 4).continuousAt.eventually_lt continuousAt_const (by simpa using ρp)
  obtain ⟨δ,δp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min r (min ε δ),d,fun n => max (K n) (J n),lt_min rp (lt_min ep δp),dp,
    fun n => (kp n).trans_le (le_max_left _ _),?_⟩
  intro a ha p hp
  obtain ⟨ar,ae,ad⟩ := (show a < r ∧ a < ε ∧ a < δ by simpa only [lt_min_iff] using ha.2)
  have al : a^4 < ρ := inc (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos ha.1]; exact ad))
  obtain ⟨s,M,P,fixed,realize⟩ := get a ⟨ha.1,ar⟩ p hp
  have bound : ‖p‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg hC.le).mpr
    intro b
    apply (pi_norm_le_iff_of_nonneg hC.le).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (component_bound _ _).trans (hp b).2
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu v A
  obtain ⟨hv,sm,sa,back,reg,unique,b⟩ := solve a ⟨ha.1,ae⟩ p bound u hu
  have h := (realize v hv).1
  have pu : ‖p+u‖ ≤ C+d := (norm_add_le _ _).trans (add_le_add bound
    ((mem_ball_zero_iff.mp hu).trans (half_lt_self dp)).le)
  have js := (jets a al.le p u pu).2
  refine ⟨hv,h,reg,back,sm,sa,?_,?_,?_,(M v).prescribed_source h reg back,
    fun i j => ((M v).prescribed_source_bound h reg back i j).2.2,
    (M v).realized_normalization h reg back⟩
  · exact fun n => (b n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro w hw
    exact ⟨unique w hw,fun eq => eq.symm ▸ back⟩
  · intro n
    exact ⟨(js n).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      (js n).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end Ricci5.Kummer.Forms.IndependentMarking
