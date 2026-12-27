import Ricci5.KummerOrbitPairMass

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
local instance instHigherMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {M : Labels → IndependentMarking} {A : Labels → Mat}
  {T : CorrectionMap} {P : BackgroundScale} {d : ℝ} {u : Labels}

def sourceCost (n : ℕ) (H K L F : ℝ) :=
  2 * (2 * (pairCost crossRow n K H + pairCost symRow n L H) + F)

theorem sourceCost_nonneg (n : ℕ) {H K L F : ℝ} (hp : 0 ≤ H) (fp : 0 ≤ F) :
    0 ≤ sourceCost n H K L F := by unfold sourceCost pairCost;positivity

theorem VariationData.relative_source_mass
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (joint : JointSmoothFamily M A T d) (hu : u ∈ ball (0:Labels) (d/2))
    (c : InnerCover M (closedBall 0 d)) {W : Resolved → ℝ} (wc : Continuous W)
    (l : List Labels) (hs : ShortLabels l) (ne : l ≠ [])
    (law : ResponseLaw M A T d (relativeField T l) (relativeSource M A T l))
    {H K L F E : ℝ} (hp : 0 ≤ H) (kp : 0 ≤ K) (lp : 0 ≤ L) (ep : 0 ≤ E)
    (mass : ∀ t, ShortLabels t → t.length < l.length →
      RowMass W (c.readField (relativeField T t u)) (H*E))
    (bg : ∀ t, ShortLabels t → t.length ≤ l.length → ∀ y,
      ‖relativeJet t ((c.site y).background M A) (u,(c.site y).coord y)‖ ≤ K)
    (low : ∀ t, ShortLabels t → t.length < l.length → ∀ y,
      ‖c.readField (relativeField T t u) y‖ ≤ L)
    (gram : RowMass W (gramLabelJet M A l u) (F*E)) :
    RowMass W (c.readSource A T u (relativeField T l u)) (sourceCost l.length H K L F * E) := by
  let X := fun y => chartView (solutionField T) (c.site y)
  let V := fun y => (c.site y).background M A
  let z := fun y => (u,(c.site y).coord y)
  let J := fun y => Complex.normSq (c.site y).i.areaCoefficient • gramLabelJet M A l u y
  have a := lower_mass wc crossRow X V z (mul_nonneg hp ep) kp true l hs mass
    (fun i h m _ => bg i h m)
  have b := lower_mass wc symRow X X z (mul_nonneg hp ep) lp false l hs mass
    (fun i h _ m => low i h (m rfl))
  have g : RowMass W J (F*E) := by
    apply gram.dom
    intro y
    unfold J
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (c.site y).area_bounds.2
  refine (((a.add b wc).add g wc).dom ?_).mono ?_
  · intro y
    let b := c.site y
    have act := c.active _ (c.used y)
    have mem : (u,b.coord y) ∈ spatialDomain (d/2) := ⟨hu,(c.reg y).2⟩
    have e : c.readSource A T u (relativeField T l u) y =
        -(pairFieldSum crossRow X V z (lowerPairs true l) y +
        pairFieldSum symRow X X z (lowerPairs false l) y + J y) := by
      funext j
      have eq := congrFun (law.eq b act (u,b.coord y) mem) j
      apply eq.trans
      rw [data.relative_split hd joint b act j l ne _ mem,lowerSource,
        data.gram_label hd b act j l hu (c.reg y).2,b.point_coord (c.reg y)]
      rfl
    rw [e,norm_neg]
  · unfold sourceCost pairCost
    exact le_of_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
