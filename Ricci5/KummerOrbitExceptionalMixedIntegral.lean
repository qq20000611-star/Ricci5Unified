import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitExceptionalMixedDescent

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


open Hopf FlatHodge
open private cover cover_preserves wrap_preserves cube denom_in_cube from Ricci5.KummerGlobalVolume

theorem liftedPair_outside (M : IndependentMarking) (b : Tip) (r : ℍ) {x : C2}
    (h : 2*(M.tip b).scale.S < flatNorm x) : M.liftedPair b r x = 0 := by
  rw [liftedPair_eq,coneMixed_outside _ _ h,mul_zero]

theorem liftedPair_integral (M : IndependentMarking) (b : Tip) {r : ℍ} (hr : r.re = 0) :
    Integrable (M.liftedPair b r) windowHaar ∧
    (∫ x, M.liftedPair b r x ∂windowHaar) =
      -(coneAxis (M.tip b) r * (Real.pi * (M.tip b).scale.a^2))/2 := by
  obtain ⟨i,z⟩ := coneMixed_integral (M.tip b) hr
  have eq : M.liftedPair b r = fun x => M.boltFactor b / 2 * coneMixed (M.tip b) r x :=
    funext (M.liftedPair_eq b r)
  rw [eq]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,z,boltFactor]
  have h := (M.tip b).scale.ha
  field_simp

theorem markedSeedPair_on_cube (M : IndependentMarking) (b : Tip) {r : ℍ} (hr : r.re = 0) (v : Source)
    (hv : v ∈ cube) (nz : v ≠ 0) :
    M.markedSeedPair b r (cover (halfPeriod b + wrap v)) = M.liftedPair b r (windowLinear v) := by
  have f : flatNorm (windowLinear v) = mass v := flat_mass v
  by_cases sm : mass v ≤ 2*(M.tip b).scale.S
  · have hx : flatNorm (windowLinear v) < coreRadius^2 :=
      f.trans_lt ((sm.trans_lt (M.tip b).scale.fit).trans (by core_bound))
    have ne : windowLinear v ≠ 0 := (map_ne_zero_iff windowLinear windowLinear.injective).mpr nz
    obtain ⟨i,hi⟩ : ∃ i, lead i (windowLinear v) ≠ 0 := by
      by_contra! h
      exact ne (Prod.ext (h false) (h true))
    have e : periods (windowLinear v) = wrap v := congrArg wrap (pair_first_second v)
    rw [←e]
    exact M.markedSeedPair_encode b hr i hi hx
  · have off : cover (halfPeriod b + wrap v) ∉ closedCore (M.tip b).scale.S b := by
      change ¬(‖halfPeriod b + (halfPeriod b + wrap v)‖ ≤ gateRadius/2 ∧
        denomAt (halfPeriod b + (halfPeriod b + wrap v)) ≤ 2*(M.tip b).scale.S)
      rw [half_center]
      rintro ⟨h,k⟩
      exact sm ((denom_in_cube hv h).symm.trans_le k)
    rw [M.markedSeedPair_outside b r off,M.liftedPair_outside b r (lt_of_not_ge (by rwa [f]))]

theorem markedSeedPair_integral (M : IndependentMarking) (b : Tip) {r : ℍ} (hr : r.re = 0)
    (hi : Integrable (M.markedSeedPair b r) flatMeasure) :
    (∫ y, M.markedSeedPair b r y ∂flatMeasure) =
      -(coneAxis (M.tip b) r * (Real.pi * (M.tip b).scale.a^2))/2 := by
  let φ := fun v : Source => cover (halfPeriod b + wrap v)
  have mp : MeasurePreserving φ (volume.restrict cube) flatMeasure :=
    cover_preserves.comp ((measurePreserving_add_left volume (halfPeriod b)).comp wrap_preserves)
  have ms : MeasurableSet cube := latticeCell_measurable
  have ne : ∀ᵐ v ∂(volume : Measure Source), v ≠ 0 := by simp [ae_iff]
  change (∫ y, M.markedSeedPair b r y ∂flatMeasure) = _
  calc
    _ = ∫ v in cube, M.markedSeedPair b r (φ v) := by
      rw [←mp.map_eq] at hi ⊢
      exact integral_map mp.measurable.aemeasurable hi.aestronglyMeasurable
    _ = ∫ v in cube, M.liftedPair b r (windowLinear v) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ms,ae_restrict_of_ae ne] with v hv hn
      exact M.markedSeedPair_on_cube b hr v hv hn
    _ = ∫ v : Source, M.liftedPair b r (windowLinear v) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv
      have h : 2*(M.tip b).scale.S < flatNorm (windowLinear v) := by
        rw [show flatNorm (windowLinear v) = mass v from flat_mass v]
        by_contra! lt
        apply hv
        apply core_latticeCell
        apply (pi_norm_le_iff_of_nonneg coreRadius_pos.le).mpr
        intro i
        have small := sq_lt_sq.mp ((component_le_mass v i).trans_lt (lt.trans_lt (M.tip b).scale.fit))
        rw [Real.norm_eq_abs]
        exact small.le.trans ((abs_of_pos (half_pos coreRadius_pos)).trans_le
          (half_le_self coreRadius_pos.le))
      rw [M.liftedPair_outside b r h]
    _ = ∫ x, M.liftedPair b r x ∂windowHaar :=
      (integral_map windowLinear.continuous.aemeasurable
        (M.liftedPair_integral b hr).1.aestronglyMeasurable).symm
    _ = _ := (M.liftedPair_integral b hr).2

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool} {g : GaugeMetric}
  {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

theorem GlobalModeData.seedMoment_eq (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (ha : 0 < a) (stay : ∀ n, M.WeightedEnergyBall a K (u n)) (b : Tip) (j : Fin 3) :
    M.seedMoment A u b j = -(A j ⬝ᵥ p b)/2 := by
  obtain ⟨i,z⟩ := d.seedMoment_marked sol h det ha stay b j
  have e (k) := (M.period b false k).symm.trans ((h b).2.2.2 false k)
  have t : coneAxis (M.tip b) (axis (A j)) * (Real.pi*(M.tip b).scale.a^2) = A j ⬝ᵥ p b := by
    rw [coneAxis,axis_coord,Finset.sum_mul,dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc,e]
  rw [z,M.markedSeedPair_integral b rfl i,t]

end Ricci5.Kummer.Forms.IndependentMarking
