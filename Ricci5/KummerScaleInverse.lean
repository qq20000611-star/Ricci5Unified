import Ricci5.KummerConeTransitions
import Ricci5.KummerConePair
import Ricci5.KummerUniformMetricSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniformity over all valid atlases, with no transition hypotheses.
The admissible perturbation size is chosen before the background. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

theorem cut_overlap {ν δ s : ℝ} (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s) :
    ∃ θ H : ℝ, 0 < θ ∧ 0 < H ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      (∀ y, (p y).valid P y δ) → OverlapTransitions P p ν s θ H := by
  obtain ⟨r,B,hr,_,read⟩ := cone_transitions lo hs
  obtain ⟨t,G,ht,hG,change⟩ := overlap_of_cone (ν:=ν) (H:=B) hd hs hr
  exact ⟨t,G,ht,hG,fun valid => change valid read⟩

theorem cut_short {ν δ s : ℝ} (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s) (le : s ≤ δ) :
    ∃ t G : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < G ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) → ShortTransitions P p ν s t G := by
  obtain ⟨r,B,hr,_,read⟩ := cut_overlap lo hd hs
  obtain ⟨t,G,ht,t1,hG,change⟩ := short_of_overlap (H:=B) lo hd hs le hr
  exact ⟨t,G,ht,t1,hG,fun small valid => change small valid (read valid)⟩

theorem cut_patch_comparison {ν α δ s K : ℝ} (lo : 0 < ν) (ha : 0 < α)
    (hb : α < 1) (hd : 0 < δ) (hs : 0 < s) (le : s ≤ δ) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      (∀ y (i j : I), |((p y).metric P (p y).center)⁻¹ i j| ≤ K) →
      PatchComparison P p ν α s C := by
  obtain ⟨t,G,ht,t1,hG,short⟩ := cut_short lo hd hs le
  obtain ⟨C,hc,compare⟩ := uniform_comparison_of_transitions hd lo ha hb ht t1 hk hG.le
  exact ⟨C,hc,fun small valid bound => compare small valid bound hs (short small valid)⟩

theorem cut_scale_nearby_solver {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < B ∧
    ∀ K : ℝ, 0 ≤ K → ∃ η M : ℝ, 0 < η ∧ 0 < M ∧
    ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ {ε : ℝ} {m : ChartMetrics}, 0 ≤ ε → ε ≤ η →
      NearbyMetric P L.patch α δ ε K m → DriftCompatible P L.patch ν α δ m →
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*ε ∧ ∀ f u, MetricEquation m u f ↔ u = T f := by
  obtain ⟨r,d,c,hr,hd,le,hc,H⟩ := cut_physical_solver lo hi ha hb
  obtain ⟨θ,A,ht,_,trans⟩ := cut_overlap lo hd (half_pos hd)
  refine ⟨min r 1,d,c,lt_min hr one_pos,hd,le,hc,?_⟩
  intro K hk
  obtain ⟨η,M,hη,hM,apply⟩ := overlap_nearby_solver (H:=A) lo ha hb hd le hc.le hk ht
  refine ⟨η,M,hη,hM,?_⟩
  intro P small
  have red : SmallScale P r := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  obtain ⟨L⟩ := H P red
  exact ⟨L,apply L (lt_min_iff.mp small.1).2.le (trans L.valid_patch)⟩

end Ricci5.Kummer.RealGeometry
