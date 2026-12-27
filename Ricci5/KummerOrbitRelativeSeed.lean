import Ricci5.KummerOrbitGramPointwise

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
local instance instRelativeSeedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def relativeFloor (c : ℝ) := Real.sqrt (c/4 / Real.pi)

theorem relativeFloor_pos {c : ℝ} (hc : 0 < c) : 0 < relativeFloor c := by
  unfold relativeFloor
  positivity

theorem relative_scale_band {c C R : ℝ} (hc : 0 < c) (rp : 0 < R)
    {p u : Labels} (band : ∀ i, magnitude (p i) ∈ Icc c C) (hu : ‖u‖ ≤ c/4)
    {M : IndependentMarking} {s : Tip → Bool} (h : M.Realizes (relativePeriod (R^8) p u) s)
    (i : Tip) : (M.tip i).scale.a ∈ Icc (relativeFloor c*R^8) (shiftFactor c C*R^8) := by
  refine ⟨?_,(scale_strip hc rp band hu h i).1⟩
  rw [(M.ratios rp h i).1,mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (relative_magnitude_strip band hu i).1 Real.pi_pos.le)) (pow_pos rp 8).le

theorem relative_response_seed {c C θ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hp : 0 < θ) (K L B : ℝ) (lp : 0 ≤ L) (bp : 0 ≤ B) :
    ∃ ε N : ℝ, 0 < ε ∧ 0 ≤ N ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ {M : Labels → IndependentMarking} {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
      {P : BackgroundScale} {d : ℝ} {p u : Labels} {s : Tip → Bool}, 0 < d →
      (∀ i, magnitude (p i) ∈ Icc c C) → u ∈ ball (0:Labels) (d/2) → ‖u‖ < c/4 →
      (∀ w, (M w).atlas = P) → (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ {H τ J Z V W X Y Q : ℝ}, (M u).NaturalSolution P s p u R K L H τ J Z V W X Y Q (T u) →
      let A := fun w => normalizer (R^8) (p+w)
      VariationData M A T P (closedBall 0 d) → JointCOne M A T d → TangentSystem M A T d →
      SpatiallySmoothFamily M A T d → MixedFamily M A T d →
      ∀ v : Labels, ‖v‖ ≤ 1 →
      (∀ b : ScaleChart (relativeFloor c) (shiftFactor c C), b.M = M u → b.a = R^8 →
        ‖b.site.backgroundRate M A v u 0‖ ≤ B) →
      ∀ b : ScaleChart (relativeFloor c) (shiftFactor c C),
      b.M = M u → b.A = A u → b.a = R^8 → b.width θ →
      ∀ r ∈ Ioo (0:ℝ) (1/2),
      (∫ x in closedBall (0:C2) r, ‖parameterField (solutionField T) v u b.site x‖^2 ∂windowHaar)
        ≤ N*b.weight^2 := by
  have mp := relativeFloor_pos hc
  have hd : 1 ≤ shiftFactor c C := le_max_left _ _
  have kp := coreFactor_pos hc
  obtain ⟨t,F,tp,fp,gram⟩ := relative_gram_mass hc hC kp hd
  obtain ⟨l,lp',reg⟩ := relative_critical_region hc C K
  obtain ⟨N,np,seed⟩ := natural_response_seed mp hd kp hp (2*(C+c/4)) K L B F lp bp fp
  have cp : 0 < coreRadius := coreRadius_pos
  refine ⟨min t (min l (min coreRadius (relativeFloor c))),N,by positivity,np,?_⟩
  intro R hr M T P d p u s dp band hu uc atlas info H τ J Z V W X Y Q sol A data ct tan spatial mix v hv bg b em ea er wide r rr
  obtain ⟨rt,h1⟩ := lt_min_iff.mp hr.2
  obtain ⟨rl,h2⟩ := lt_min_iff.mp h1
  obtain ⟨rc,rm⟩ := lt_min_iff.mp h2
  have ro : R ≤ 1 := rc.le.trans core_le_one
  have ra : R^8 ≤ R := pow_le_of_le_one hr.1.le ro (by decide)
  obtain ⟨f,maj,fi,fm⟩ := gram R ⟨hr.1,rt⟩ M P s p u atlas band uc info v hv
  obtain ⟨sm,tiny,region⟩ := reg R ⟨hr.1,rl⟩
  have h := info.self_of_nhds
  have shift := region p band u uc.le _ _ h
  have small : b.small := ⟨er.le.trans (ra.trans rc.le),er.le.trans (ra.trans rm.le)⟩
  exact seed dp ⟨hr.1,ro⟩ hu atlas sol (fun i => (relative_magnitude_strip band uc.le i).2)
    (relative_scale_band hc hr.1 band uc.le h) shift sm tiny data v
    (data.response dp ct tan spatial mix v) bg f maj fi fm b em ea er small wide r rr

end Ricci5.Kummer.Forms.IndependentMarking
