import Ricci5.KummerOrbitB1PhysicalCover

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
local instance instOrbitB1WeightTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! Comparability with the truncated distance to a tip and the exterior weight. -/
namespace Length

def distanceToBolt (l : ℝ) (q : affineDomain) := l * Real.sqrt (radiusSq q.val)

def WeightControl (l : ℝ) : Prop :=
  ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ a ∈ Ioc (0:ℝ) 1,
    (∀ (b : Tip) (side : Bool) (q : affineDomain),
      let y := chartParam b side q
      let w := min 1 (l*a + distanceToBolt l q)
      w/2 ≤ scaleRadius l a y ∧ scaleRadius l a y ≤ U*w) ∧
    ∀ y ∉ capZone, L ≤ scaleRadius l a y ∧ scaleRadius l a y ≤ U

theorem weight_control {l : ℝ} (hl : 0 < l) (hf : 0 < fixedS) : WeightControl l := by
  obtain ⟨D,dp,upper⟩ := RealGeometry.GaugeWeight.radius_upper
  obtain ⟨c,_,cp,_,lower⟩ := outer_fourth_bounds hf
  refine ⟨l*c^(1/4:ℝ),max 1 (l*D),mul_pos hl (Real.rpow_pos_of_pos cp _),
    lt_max_of_lt_left one_pos,?_⟩
  intro a ha
  have hi (y) : scaleRadius l a y ≤ max 1 (l*D) :=
    le_max_of_le_right (mul_le_mul_of_nonneg_left (upper ha.1 ha.2 y) hl.le)
  constructor
  · intro b side q y w
    let t := radiusAt a y
    let r := Real.sqrt (radiusSq q.val)
    have hn : 0 ≤ r := Real.sqrt_nonneg _
    have he : r^2 = radiusSq q.val := Real.sq_sqrt (radiusSq_nonneg _)
    have ht : a ≤ t := radius_lower ha.1 y
    obtain ⟨lo,_,up⟩ := cap_radius_bounds ha.1 b side q
    have hr : r ≤ t := (sq_le_sq₀ hn (ha.1.trans_le ht).le).mp (he.le.trans lo)
    have eu : t^2 ≤ a^2 + r^2 := by rw [he];exact up
    have tu : t ≤ a + r := (sq_le_sq₀ (ha.1.trans_le ht).le (add_nonneg ha.1.le hn)).mp
      (eu.trans (by nlinarith only [mul_nonneg ha.1.le hn]))
    have wm : w = min 1 (l * (a+r)) := by rw [mul_add];rfl
    rw [wm]
    constructor
    · apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      apply (min_le_right _ _).trans
      change _ ≤ l*t*2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [ht,hr]) hl.le
    · rcases min_choice (1:ℝ) (l*(a+r)) with e|e
      · rw [e,mul_one]
        exact hi y
      · rw [e]
        exact (mul_le_mul_of_nonneg_left tu hl.le).trans
          (le_mul_of_one_le_left (mul_nonneg hl.le (add_nonneg ha.1.le hn)) (le_max_left _ _))
  · intro y hy
    exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow cp.le
      (lower ha.1.le ha.2 y (far_active hy)).1 (by norm_num : (0:ℝ) ≤ 1/4)) hl.le,hi y⟩

end Length

end Ricci5.Kummer.Forms.IndependentMarking
