import Ricci5.KummerOrbitMixedRealization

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
local instance instNaturalTensorGramTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator
open QuatCalc

def naturalGram (a : ℝ) (p u : Labels) (i l : ModeIndex) : ℝ :=
  (if i = l then 1 else 0) + gramPolynomial i l (correctedPeriods a p u)

theorem corrected_gram_factor (a : ℝ) (p : Labels) (i l : ModeIndex) :
    (fun w => naturalGram a p w i l - (if i = l then 1 else 0)) =
      a^4 • (fun w => gramPolynomial i l (changeLabels (-(a^4)) (p+w))) := by
  funext w
  rw [naturalGram,add_sub_cancel_left]
  simp only [gramPolynomial,correctedPeriods,Pi.smul_apply,dotProduct_smul,smul_dotProduct,
    smul_eq_mul]
  ring

theorem uniform_natural_gram (C d : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ a : ℝ, a^4 ≤ r → ∀ p : Labels, ‖p‖ ≤ C → ∀ u ∈ ball (0:Labels) d, ∀ i l,
      ‖iteratedFDeriv ℝ n (fun w => naturalGram a p w i l - (if i = l then 1 else 0)) u‖ ≤
        L * a^4 := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood (C+d)
  let S := Icc (-r) r ×ˢ closedBall (0:Labels) (C+d)
  have cp : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  let f := fun (j : ModeIndex × ModeIndex) (x : ℝ × Labels) =>
    gramPolynomial j.1 j.2 (changeLabels x.1 x.2)
  have sm (j) (x) (hx : x ∈ S) : ContDiffAt ℝ ∞ (f j) x :=
    (gramPolynomial_smooth j.1 j.2).contDiffAt.comp x
      ((reg x.1 (abs_le.mpr hx.1) x.2 (mem_closedBall_zero_iff.mp hx.2)).2.1.of_le le_top)
  refine ⟨r,rp,?_⟩
  intro n
  have b (j) := cp.exists_bound_of_continuousOn (f:=iteratedFDeriv ℝ n (f j))
    (fun x hx => ((sm j x hx).continuousAt_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousWithinAt)
  choose K hK using b
  refine ⟨∑ j, |K j|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro a ha p hp u hu i l
  have m : (-(a^4),p+u) ∈ S :=
    ⟨abs_le.mp (by rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ a^4)];exact ha),
      mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add hp (mem_ball_zero_iff.mp hu).le))⟩
  have s := (sm (i,l) _ m).of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)
  let g := fun q => f (i,l) (-(a^4),q)
  have sg : ContDiffAt ℝ n g (p+u) := s.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  rw [corrected_gram_factor]
  change ‖iteratedFDeriv ℝ n (a^4 • (fun w => g (p+w))) u‖ ≤ _
  have sh : ContDiffAt ℝ n (fun w => g (p+w)) u := sg.comp u (contDiffAt_const.add contDiffAt_id)
  rw [iteratedFDeriv_const_smul_apply sh,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ a^4),
    iteratedFDeriv_comp_add_left,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact ((PeriodChart.slice_bound s).trans ((hK (i,l) _ m).trans (le_abs_self _))).trans
    (Finset.single_le_sum (f:=fun j => |K j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,l)))


def NaturalModeGram (M : IndependentMarking) (P : BackgroundScale) (A : Mat)
    (seq : OrbitSeq) (ξ : Labels) (G : ModeIndex → ModeIndex → ℝ) : Prop :=
  ∃ X U Q, M.GlobalModeData A seq (RealGeometry.smoothMetric P) X U Q ∧
    M.PeriodModes A seq U Q ξ ∧ (∀ b, M.ExceptionalDual b (U b)) ∧
    (∃ E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y), ∀ y, M.MetricBasis A seq y (E y)) ∧
    ∀ E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y), (∀ y, M.MetricBasis A seq y (E y)) →
      M.tensorGram A seq Q E = G ∧ ∀ i l : ModeIndex,
        Integrable (fun y => ∑ j, ∑ k, M.modeFamily A seq Q i y (E y j) (E y k) *
          M.modeFamily A seq Q l y (E y j) (E y k)) kummerVolume

theorem NaturalSolution.modeGram {M : IndependentMarking} {P : BackgroundScale}
    {s : Tip → Bool} {p u : Labels} {R K L H θ J B Z D W Y N : ℝ}
    {T : SmoothPotentialTriple → SmoothPotentialTriple}
    (sol : M.NaturalSolution P s p u R K L H θ J B Z D W Y N T) :
    M.NaturalModeGram P (normalizer (R^8) (p+u)) (fun n : ℕ => T^[n] originTriple)
      (correctedPeriods (R^8) p u) (naturalGram (R^8) p u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,X,U,Q,data,m,dual⟩ := sol
  choose E he using data.metricBasis
  refine ⟨X,U,Q,data,m,dual,⟨E,he⟩,?_⟩
  intro F hf
  refine ⟨?_,data.tensor_integrable m.toModeIntegrals F hf⟩
  rw [data.tensorGram_eq m.toModeIntegrals F hf]
  exact funext fun i => funext fun l => m.entries i l

theorem natural_tensor_gram_jets {C : ℝ} (hC : 0 < C) (d : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ L₀ : ℕ → ℝ, (∀ n, 0 ≤ L₀ n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ≤ C) →
      ∀ {M : Labels → IndependentMarking} {P : BackgroundScale} {s : Tip → Bool}
        {K L H θ J B Z D W Y N : ℝ} {T : CorrectionMap},
      (∀ u ∈ ball (0:Labels) d, (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) →
      ∃ G : Labels → ModeIndex → ModeIndex → ℝ, ∀ u ∈ ball (0:Labels) d,
        (M u).NaturalModeGram P (normalizer (R^8) (p+u)) (correctionOrbit T u)
          (correctedPeriods (R^8) p u) (G u) ∧
        ∀ n i l, ‖iteratedFDeriv ℝ n (fun w => G w i l - (if i = l then 1 else 0)) u‖ ≤
          L₀ n * (R^8)^4 := by
  obtain ⟨r,rp,bd⟩ := uniform_natural_gram C d
  choose L lp est using bd
  refine ⟨min r 1,lt_min rp one_pos,L,lp,?_⟩
  intro R hr p hp M P s K L H θ J B Z D W Y N T sol
  obtain ⟨lo,hi⟩ := lt_min_iff.mp hr.2
  have ra : (R^8)^4 ≤ r := by
    rw [←pow_mul]
    exact (pow_le_of_le_one hr.1.le hi.le (by decide)).trans lo.le
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (hp b))
  exact ⟨naturalGram (R^8) p,fun u hu =>
    ⟨(sol u hu).modeGram,fun n => est n _ ra p np u hu⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
