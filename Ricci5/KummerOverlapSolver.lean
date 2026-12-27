import Ricci5.KummerCoreCases
import Ricci5.KummerSameSide

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The change of coordinates in the uniform inverse theorem only has
to be checked on the two nontrivial types of core overlap. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine
open LocalMetric LocalMetric.ShiftedSlice Schauder.SecondOrder

def OverlapTransitions (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν s θ H : ℝ) : Prop :=
  ∀ (b : Tip) (i : Bool) (a : C2) (h : ℝ), 0 < h → h ≤ 1 → Admissible P h (.core b i a) →
    ∀ j, ∀ x ∈ closedBall (0:E) h, ∀ z ∈ closedBall (0:E) h, x ≠ z → ‖x-z‖ < θ*h →
    ∀ f : affineDomain, CapHodgeScale.linear P.a (CenteredCap.location a x) = f.val →
      CoreOverlap P b i (CenteredCap.location a x) (p (chartParam b i f)) →
      ReadsPair P p ν s H (.core b i a) h j x z

theorem core_of_overlap {ν δ s θ H : ℝ} (hd : 0 < δ) (hs : 0 < s) (ht : 0 < θ) :
    ∃ t G : ℝ, 0 < t ∧ 0 < G ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      (∀ y, (p y).valid P y δ) →
      OverlapTransitions P p ν s θ H → CoreTransitions P p ν s t G := by
  obtain ⟨r,M,hr,hM,same⟩ := same_side_transitions hd hs
  refine ⟨min r θ,max M H,lt_min hr ht,hM.trans_le (le_max_left _ _),?_⟩
  intro P p valid overlap b i a h hh one ad j x hx z hz ne close
  obtain ⟨f,eq,base|change⟩ := core_cases valid ad hx
  · have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
    exact (same (valid _) hh one ad hx size base ν j).mono hs.le (le_max_left _ _)
  · have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    exact (overlap b i a h hh one ad j x hx z hz ne size f eq change).mono hs.le (le_max_right _ _)

theorem short_of_overlap {ν δ s θ H : ℝ} (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s)
    (le : s ≤ δ) (ht : 0 < θ) :
    ∃ t G : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < G ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      OverlapTransitions P p ν s θ H → ShortTransitions P p ν s t G := by
  obtain ⟨r,M,hr,_,core⟩ := core_of_overlap (ν:=ν) (H:=H) hd hs ht
  obtain ⟨t,G,t0,t1,g0,short⟩ := short_of_core (H:=M) lo hd hs le hr
  exact ⟨t,G,t0,t1,g0,fun small valid change => short small valid (core valid change)⟩

theorem overlap_nearby_solver {ν α δ B K θ H : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1) (hB : 0 ≤ B) (hk : 0 ≤ K)
    (ht : 0 < θ) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ {P : BackgroundScale} (L : PhysicalSolver P ν α δ B),
      P.a ≤ 1 → OverlapTransitions P L.patch ν (δ/2) θ H →
      ∀ {ε : ℝ} {m : ChartMetrics}, 0 ≤ ε → ε ≤ η →
      NearbyMetric P L.patch α δ ε K m → DriftCompatible P L.patch ν α δ m →
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*ε ∧ ∀ f u, MetricEquation m u f ↔ u = T f := by
  obtain ⟨t,G,t0,t1,g0,short⟩ := short_of_overlap (H:=H) lo hd (half_pos hd) (half_lt_self hd).le ht
  obtain ⟨η,M,hη,hM,solve⟩ := uniform_nearby_solver lo ha hb hd le hB hk g0.le t0 t1
  exact ⟨η,M,hη,hM,fun L small change => solve L small (short small L.valid_patch change)⟩

end Ricci5.Kummer.RealGeometry
