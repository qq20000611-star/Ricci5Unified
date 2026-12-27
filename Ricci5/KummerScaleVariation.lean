import Ricci5.KummerScaleInverse
import Ricci5.KummerOverlapVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The perturbation threshold and the derivative constants are chosen
before the cut Kummer background, solver, coefficient path and source. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance scaleJet1 : NormedAddCommGroup FullJet := inferInstance
local instance scaleJet2 : NormedSpace ℝ FullJet := inferInstance
local instance scaleJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance scaleJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1200000 in
theorem cut_scale_variation {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < B ∧
    ∀ K : ℝ, 0 ≤ K → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
    ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ {m : ℝ → ChartMetrics} {d : ℝ → JetRows} {t : ℝ},
      (∀ᶠ a in 𝓝 t, NearbyMetric P L.patch α δ η K (m a) ∧
        DriftCompatible P L.patch ν α δ (m a)) →
      LipschitzJetDerivative L.patch δ m d t →
      ∃ T D, MetricVariation P L.patch ν α δ B m (d t) t T D ∧
        ∀ M : ℝ, 0 ≤ M →
        (∀ y j, ∀ x ∈ closedBall (L.patch y).center (δ/2), ‖d t y j x‖ ≤ M) →
        (∀ y j, ∀ x ∈ closedBall (L.patch y).center (δ/2),
          ∀ z ∈ closedBall (L.patch y).center (δ/2), ‖d t y j x - d t y j z‖ ≤ M * dist x z ^ α) →
        ‖D‖ ≤ 4*C*M ∧ ‖deriv T t‖ ≤ 16*B^2*C*M := by
  obtain ⟨r,δ,B,hr,hd,le,hb',H⟩ := cut_physical_solver lo hi ha hb
  obtain ⟨θ,A,ht,_,trans⟩ := cut_overlap lo hd (half_pos hd)
  refine ⟨min r 1,δ,B,lt_min hr one_pos,hd,le,hb',?_⟩
  intro K hk
  obtain ⟨η,C,hη,hC,vary⟩ := overlap_regular_variation (H:=A) lo ha hb hd le hb'.le hk ht
  refine ⟨η,C,hη,hC,?_⟩
  intro P small
  have red : SmallScale P r := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  obtain ⟨L⟩ := H P red
  exact ⟨L,vary L (lt_min_iff.mp small.1).2.le (trans L.valid_patch)⟩

end Ricci5.Kummer.RealGeometry
