import Ricci5.KummerSpatialRows
import Ricci5.KummerAreaCoefficients

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The new derivative bound for the actual rough operator on every
patch. The relative length can be selected separately at every tip. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
set_option synthInstance.maxSize 8192
local instance areaDerivJet1 : NormedAddCommGroup FullJet := inferInstance
local instance areaDerivJet2 : NormedSpace ℝ FullJet := inferInstance
local instance areaDerivJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance areaDerivJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1900000 in
theorem area_spatial_rows {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ b ∈ closedBall (1:ℝ) (1/2), ∀ y j,
      DerivativeBound (roughCLM (areaPath P p b y) 1 j) (p y).center (δ/2) α M := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  obtain ⟨M,hm,bound⟩ := (box hd le).coefficient_derivative ha hb (by linarith)
  refine ⟨min ε capScaleThreshold,M,lt_min he capScaleThreshold_pos,hm,?_⟩
  intro P p small valid b hit y j
  have ps : SmallScale P ε := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  have cs : SmallScale P capScaleThreshold := ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  have est := bound (areaLabel P (p y)) (areaLabel_mem ps (valid y)) b hit j
  rw [areaLabel_center] at est
  apply est.transfer (half_lt_self hd).le le_rfl
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with z hz
  apply roughCLM_germ
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact (areaPath_eq cs valid le hit y hw).symm

end Ricci5.Kummer.RealGeometry
