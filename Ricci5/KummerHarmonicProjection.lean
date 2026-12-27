import Ricci5.KummerHarmonicJet
import Ricci5.KummerUniformWeightIntegral
import Ricci5.KummerNonlinearBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Bounded elimination of the three wedge moments in the B1 target space. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000
open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

open RealGeometry.GaugeWeight (radiusAt radius_lower radius_upper)
open private coord_le from Ricci5.KummerNonlinearBackground

theorem realizes_pos {M : IndependentMarking} {p : Periods} {s : Tip → Bool}
    (h : M.Realizes p s) (b : Tip) : 0 < magnitude (p b) := by
  rw [← (h b).2.1]
  exact mul_pos Real.pi_pos (sq_pos_of_pos (M.tip b).scale.ha)

theorem density_model (M : IndependentMarking) {p : Periods} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) :
    ∃ b : Tip, M.wedgeDensity y = raw ((M.tip b).scale.relativeDensity y) (p b) :=
  ⟨_, M.frame_raw h _ (M.atlas.frame_active y)⟩

theorem wedge_norm (M : IndependentMarking) {p : Periods} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) : ‖M.wedgeDensity y‖ ≤ 6 := by
  obtain ⟨b,e⟩ := M.density_model h y
  let P := (M.tip b).scale
  have d : |P.relativeDensity y-1| ≤ 1 :=
    (P.uniform_relativeDensity y).trans ((div_le_one (by have := P.hS; positivity)).mpr P.small.le)
  rw [e,show (6:ℝ)=3*2 by norm_num]
  apply Ricci5.PeriodMoments.norm_le_three_of_entries (by norm_num)
  intro i j
  have di : |if i=j then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hi := coord_le (realizes_pos h b) i
  have hj := coord_le (realizes_pos h b) j
  have prod := mul_le_mul (mul_le_mul d hi (abs_nonneg _) zero_le_one) hj
    (abs_nonneg _) (by norm_num)
  exact (add_le_add di prod).trans (by norm_num)

theorem weighted_projection {β : ℝ} (hp : 0 < β) (hb : β < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ (M : IndependentMarking) (p : Periods) (s : Tip → Bool),
    M.Realizes p s → ‖p‖ ≤ 1/8 → ∀ L : ℝ, 0 ≤ L →
    ∀ f : Resolved → Period, (∀ i, AEStronglyMeasurable (fun y => f y i) flatMeasure) →
    (∀ y, ‖f y‖ ≤ L * radiusAt a y ^ (-β)) →
      (∀ i, Integrable (fun y => f y i) flatMeasure) ∧
      (∀ v, moment (f - M.basisTerm v) = 0 ↔ v = harmonicCoeff p f) ∧
      ‖harmonicCoeff p f‖ ≤ C*L ∧
      moment (M.removeMoments p f) = 0 ∧
      (∀ i, Integrable (fun y => M.removeMoments p f y i) flatMeasure) ∧
      (∀ y, ‖M.removeMoments p f y‖ ≤ C*L*radiusAt a y ^ (-β)) := by
  obtain ⟨B,bp,get⟩ := uniform_moment_bound hp hb
  obtain ⟨D,dp,upper⟩ := radius_upper
  let C := max (2*B) (1+6*(2*B)*D^β)
  have bc : 2*B ≤ C := le_max_left _ _
  refine ⟨C,(by positivity : 0 < 2*B).trans_le bc,?_⟩
  intro a ha M p s h hs L hl f hf hL
  obtain ⟨hi,hm⟩ := get a ha L hl f hf hL
  have hc : ‖harmonicCoeff p f‖ ≤ 2*B*L :=
    (coeff_bound hs f).trans ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  have unique := M.zero_moment_iff h hs hi
  refine ⟨hi,unique,hc.trans (mul_le_mul_of_nonneg_right bc hl),(unique _).mpr rfl,
    fun i => (hi i).sub ((M.basis_moment h (harmonicCoeff p f)).1 i),?_⟩
  intro y
  have hr := ha.1.trans_le (radius_lower ha.1 y)
  have hr' : 1 ≤ D^β * radiusAt a y ^ (-β) := by
    rw [Real.rpow_neg hr.le,←div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (Real.rpow_le_rpow hr.le (upper ha.1 ha.2 y) hp.le)
  have bg : ‖M.basisTerm (harmonicCoeff p f) y‖ ≤ 6*(2*B*L) :=
    (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul (M.wedge_norm h y) hc
      (norm_nonneg _) (by norm_num))
  calc
    _ ≤ ‖f y‖ + ‖M.basisTerm (harmonicCoeff p f) y‖ := norm_sub_le _ _
    _ ≤ L * radiusAt a y ^ (-β) + 6*(2*B*L)*(D^β * radiusAt a y ^ (-β)) :=
      add_le_add (hL _) (bg.trans (le_mul_of_one_le_right (by positivity) hr'))
    _ = (1+6*(2*B)*D^β)*L*radiusAt a y ^ (-β) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Ricci5.Kummer.Forms.IndependentMarking
