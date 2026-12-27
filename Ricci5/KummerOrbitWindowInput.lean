import Ricci5.KummerOrbitWindowSmoothing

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem jet_zero_bound (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) (r : ℝ) (b : SmoothPotentialTriple)
    (sub : closedBall (0:C2) 2 ⊆ M.zoomDomain i o r r) {t : ℝ} (lt : t < 3/2)
    {E : ℝ} (bd : fieldMass i o r r (closedBall 0 2) b ≤ E) :
    EnergyJets t (chartTriple i o r r b) 0 E := by
  intro l _ hl j
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  let K := closedBall (0:C2) 2
  have hk : IsCompact K := isCompact_closedBall _ _
  let f (k : Fin 3) (x : C2) := ‖scaledExact i o r r (b.val k) x‖^2
  have fi (k) (_ : k ∈ Finset.univ) : IntegrableOn (f k) K windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    intro x hx
    have d : zoom o r r x ∈ i.domain := i.chart_target ▸ (sub hx).1
    exact ((scaledExact_regular (b.property k) d).1.continuousAt.norm.pow 2).continuousWithinAt
  refine le_trans ?_ bd
  change (∫ x in closedBall (0:C2) t, f j x ∂windowHaar) ≤ ∫ x in K, ∑ k, f k x ∂windowHaar
  refine (setIntegral_mono_set (fi j (Finset.mem_univ _)) (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall (closedBall_subset_closedBall (by linarith : t ≤ 2)))).trans ?_
  exact integral_mono (fi j (Finset.mem_univ _)) (integrable_finsetSum _ fi)
    fun x => Finset.single_le_sum (f:=fun k => f k x) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem window_input :
    ∃ G F : ℝ, 0 < G ∧ 0 < F ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose →
    ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {r : ℝ}, 0 < r →
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r →
    ∀ (b : SmoothPotentialTriple) (t : ℝ), t < 3/2 →
      (∀ {a k : ℝ}, 0 < a → M.WeightedEnergyBall a k b →
        EnergyJets t (chartTriple (.window w) o r r b) 0 (G * (k * gain a)^2)) ∧
      (∀ {D : ℝ}, M.energyGap b originTriple ≤ D →
        EnergyJets t (chartTriple (.window w) o r r b) 0 (F * D / r^4)) := by
  by_cases ne : Nonempty IndependentMarking
  case neg => exact ⟨1,1,one_pos,one_pos,fun M => (ne ⟨M⟩).elim⟩
  obtain ⟨N⟩ := ne
  let J : Set RowJetData := {(N.localRows (.window 0) 0,0)}
  have hj : IsCompact J := isCompact_singleton
  have kn : ∀ z ∈ J, negativeKernel z.1 := by
    intro z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact N.localRows_kernel _ _
  obtain ⟨G,gp,amp⟩ := scaled_control hj kn
  obtain ⟨F,fp,bd⟩ := uniform_field_mass hj kn
  let K := closedBall (0:C2) 2
  have hk : IsCompact K := isCompact_closedBall _ _
  have nn : 0 ≤ windowHaar.real K := ENNReal.toReal_nonneg
  refine ⟨(1+windowHaar.real K)*3*G,F,by positivity,fp,?_⟩
  intro M p s h det w inst o r hr sub b t lt
  let i := ChartIndex.window w
  have rows : MapsTo (rowJet (M.scaledRows i o r r)) K J := fun x _ =>
    mem_singleton_iff.mpr (flat_row_jet M N w o x hr)
  constructor
  · intro a k ap ball
    apply M.jet_zero_bound i o r b sub lt
    let D := G*(k*gain a)^2
    have di : IntegrableOn (fun x => ∑ j, ‖scaledExact i o r r (b.val j) x‖^2) K windowHaar := by
      apply ContinuousOn.integrableOn_compact hk
      apply continuousOn_finsetSum
      intro j _ x hx
      have d : zoom o r r x ∈ i.domain := i.chart_target ▸ (sub hx).1
      exact ((scaledExact_regular (b.property j) d).1.continuousAt.norm.pow 2).continuousWithinAt
    have e : fieldMass i o r r K b ≤ ∫ _ in K, 3 * D ∂windowHaar := by
      apply setIntegral_mono_on di (integrableOn_const hk.measure_lt_top.ne) hk.measurableSet
      intro x hx
      have norm := (amp M h det i o hr hr x (sub hx) (rows hx) b).trans
        (mul_le_mul_of_nonneg_left (ball.uniform h ap _) gp.le)
      have z (j : Fin 3) : ‖scaledExact i o r r (b.val j) x‖^2 ≤ D :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (chartTriple i o r r b x) j) 2).trans norm
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => z j)
    rw [setIntegral_const,smul_eq_mul] at e
    unfold D at e
    linarith only [e,mul_nonneg gp.le (sq_nonneg (k*gain a))]
  · intro D le
    apply M.jet_zero_bound i o r b sub lt
    rw [le_div_iff₀ (pow_pos hr _),mul_comm _ (r^4),show r^4 = (r*r)^2 by ring]
    exact (bd M h det i o hr hr hk sub rows b).trans (mul_le_mul_of_nonneg_left le fp.le)

end Ricci5.Kummer.Forms.IndependentMarking
