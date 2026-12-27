import Ricci5.KummerRelativeMetric
import Ricci5.KummerJetGerm
import Ricci5.KummerNearbyGerm
import Ricci5.KummerBoxInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Actual changes of cap area on the fixed Kummer charts satisfy the
row and operator derivative estimates, uniformly in the cut scales. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric Annular

set_option synthInstance.maxSize 4096
local instance areaJet1 : NormedAddCommGroup FullJet := inferInstance
local instance areaJet2 : NormedSpace ℝ FullJet := inferInstance
local instance areaJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance areaJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

def areaJet (P : BackgroundScale) (p : Resolved → SchauderPatch) : ℝ → JetRows :=
  boxJet areaProfile (areaLabel P ∘ p)

set_option maxHeartbeats 1000000 in
theorem area_metric_bounds {α δ : ℝ} (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r K M : ℝ, 0 < r ∧ 0 < K ∧ 0 < M ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      (∀ b ∈ closedBall (1:ℝ) (1/2), ∀ ε : ℝ, dist b 1 ≤ ε →
        NearbyMetric P p α δ ε K (areaPath P p b)) ∧
      LipschitzJetDerivative p δ (areaPath P p) (areaJet P p) 1 ∧
      (∀ y j, ∀ x ∈ closedBall (p y).center (δ/2), ‖areaJet P p 1 y j x‖ ≤ M) ∧
      (∀ y j, ∀ x ∈ closedBall (p y).center (δ/2),
        ∀ z ∈ closedBall (p y).center (δ/2),
          ‖areaJet P p 1 y j x - areaJet P p 1 y j z‖ ≤ M * dist x z ^ α) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have h := box hd le
  have d1 : δ ≤ 1 := le.trans (by norm_num)
  obtain ⟨K,hk,near⟩ := h.nearby hd d1 ha hb
  obtain ⟨M,hm,est⟩ := h.jet_bound hd d1 ha hb
  refine ⟨min ε capScaleThreshold,K,M,lt_min he capScaleThreshold_pos,hk,hm,?_⟩
  intro P p small valid
  have ps : SmallScale P ε := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  have cs : SmallScale P capScaleThreshold := ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  let a := areaLabel P ∘ p
  have mem (y) : a y ∈ areaLabels ε δ := areaLabel_mem ps (valid y)
  have center (y) : areaCenter (a y) = (p y).center := areaLabel_center P (p y)
  have base (y) : EqOn (areaProfile (1,a y)) ((p y).metric P) (ball (p y).center δ) := by
    rw [← areaPath_one P p y]
    exact areaPath_eq cs valid le (mem_closedBall_self (by norm_num)) y
  refine ⟨?_,?_,est a mem center⟩
  · intro b hit d lt
    exact (near a mem center base b hit d lt).congr hd (areaPath_eq cs valid le hit)
  · apply (h.lipschitz a mem center).congr
    filter_upwards [closedBall_mem_nhds (1:ℝ) (by norm_num : (0:ℝ) < 1/2)] with b hit
    exact areaPath_eq cs valid le hit

end Ricci5.Kummer.RealGeometry
