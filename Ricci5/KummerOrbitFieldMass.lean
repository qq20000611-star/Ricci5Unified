import Ricci5.KummerOrbitZoomIntegral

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

def fieldMass (i : ChartIndex) (o : C2) (r t : ℝ) (K : Set C2) (b : SmoothPotentialTriple) :=
  ∫ x in K, ∑ j, ‖scaledExact i o r t (b.val j) x‖^2 ∂windowHaar

theorem uniform_field_mass {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) :
    ∃ G : ℝ, 0 < G ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
      M.Realizes p s → M.densityClose →
      ∀ (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ}, 0 < r → 0 < t →
      ∀ {K : Set C2}, IsCompact K → K ⊆ M.zoomDomain i o r t →
      MapsTo (rowJet (M.scaledRows i o r t)) K L →
      ∀ b : SmoothPotentialTriple, (r*t)^2 * fieldMass i o r t K b ≤ G * M.energyGap b originTriple := by
  obtain ⟨G,gp,amp⟩ := scaled_control hl kn
  refine ⟨6*G,by positivity,?_⟩
  intro M p s h det i inst o r t hr ht K hk sub rows b
  let D := fun x => ∑ j, ‖scaledExact i o r t (b.val j) x‖^2
  have di : IntegrableOn D K windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    apply continuousOn_finsetSum
    intro j _ x hx
    have dx : zoom o r t x ∈ i.domain := i.chart_target ▸ (sub hx).1
    exact ((scaledExact_regular (b.property j) dx).1.continuousAt.norm.pow 2).continuousWithinAt
  have bi := M.energyGap_integrable h b originTriple
  rw [show originTriple.val = 0 from rfl,sub_zero] at bi
  have z := zoom_integral_le i o hr ht hk (fun _ hx => (sub hx).1) (bi.const_mul (3*G))
    (fun y => mul_nonneg (by positivity) (M.tripleEnergy_nonneg h _ y)) di (by
      intro x hx
      let y := i.chart.symm (zoom o r t x)
      have bd (j : Fin 3) : ‖scaledExact i o r t (b.val j) x‖^2 ≤ G * M.tripleEnergy b.val y :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (chartTriple i o r t b x) j) 2).trans
          (amp M h det i o hr ht x (sub hx) (rows hx) b)
      change D x ≤ 3*G*M.tripleEnergy b.val y
      unfold D
      rw [Fin.sum_univ_three]
      linarith only [bd 0,bd 1,bd 2])
  rw [integral_const_mul] at z
  have ac : 1/2 ≤ 2 * Complex.normSq i.areaCoefficient := by
    cases i with
    | window _ => norm_num [ChartIndex.areaCoefficient]
    | cap _ s => cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  have nn : 0 ≤ ∫ x in K, D x ∂windowHaar :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [energyGap,show originTriple.val = 0 from rfl,sub_zero]
  change (r*t)^2 * (∫ x in K, D x ∂windowHaar) ≤ _
  linarith only [z,mul_le_mul_of_nonneg_right ac (mul_nonneg (sq_nonneg (r*t)) nn)]

theorem forcingMass_flat (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (w : Torus) [Nonempty (ChartIndex.window w).domain]
    (o : C2) (r : ℝ) {K : Set C2} (hk : IsCompact K)
    (sub : K ⊆ M.zoomDomain (.window w) o r r) (χ : C2 → ℝ) (v : C2)
    (A : Mat) (b : SmoothPotentialTriple) :
    M.forcingMass (.window w) o r r K χ v A b = fieldMass (.window w) o r r K b := by
  apply setIntegral_congr_fun hk.measurableSet
  intro x hx
  simp [dataMass,dCost,M.flat_seed_deriv h w o r A _ (sub hx)]

end Ricci5.Kummer.Forms.IndependentMarking
