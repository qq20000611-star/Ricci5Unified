import Ricci5.KummerOuterTransitions
import Ricci5.KummerUniformMetricSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Only cap tests and bounded-scale shell tests with a cap solution
center need an additional change-of-coordinates argument. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder.SecondOrder

def InnerTransitions (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν s D θ H : ℝ) : Prop :=
  ∀ c h, 0 < h → h ≤ 1 → Admissible P h c → ∀ j, ∀ x ∈ closedBall (0:E) h,
    ∀ z ∈ closedBall (0:E) h, x ≠ z → ‖x-z‖ < θ*h →
      InnerTest P p D c x → ReadsPair P p ν s H c h j x z

theorem ReadsPair.mono {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν s H G h : ℝ} {c : LocalPatch} {j : I} {x z : E}
    (r : ReadsPair P p ν s H c h j x z) (hs : 0 ≤ s) (le : H ≤ G) :
    ReadsPair P p ν s G c h j x z := by
  obtain ⟨y,v,w,L,R,hv,hw,l,sub,dist,read⟩ := r
  exact ⟨y,v,w,L,R,hv,hw,l.trans le,
    sub.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)),
    dist.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hs)
      (norm_nonneg _)),read⟩

theorem short_of_inner {ν δ s : ℝ} (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s) (le : s ≤ δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {θ H : ℝ}, 0 < θ →
    ∃ t G : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < G ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      InnerTransitions P p ν s D θ H → ShortTransitions P p ν s t G := by
  obtain ⟨D,r,M,hD,hr,r1,hM,out⟩ := outer_transitions lo hd hs le
  refine ⟨D,hD,?_⟩
  intro θ H ht
  refine ⟨min r θ,max M H,lt_min hr ht,(min_le_left _ _).trans r1,
    hM.trans_le (le_max_left _ _),?_⟩
  intro P p small valid inner c h hh one ad j x hx z hz ne close
  by_cases test : InnerTest P p D c x
  · have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    exact (inner c h hh one ad j x hx z hz ne size test).mono hs.le (le_max_right _ _)
  · have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
    exact (out small valid c h hh one ad j x hx z hz size test).mono hs.le (le_max_left _ _)

theorem inner_nearby_solver {ν α δ B K : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1) (hB : 0 ≤ B) (hk : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {θ H : ℝ}, 0 < θ →
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ {P : BackgroundScale} (L : PhysicalSolver P ν α δ B),
      P.a ≤ 1 → InnerTransitions P L.patch ν (δ/2) D θ H →
      ∀ {ε : ℝ} {m : ChartMetrics}, 0 ≤ ε → ε ≤ η →
      NearbyMetric P L.patch α δ ε K m → DriftCompatible P L.patch ν α δ m →
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*ε ∧ ∀ f u, MetricEquation m u f ↔ u = T f := by
  obtain ⟨D,hD,reduction⟩ := short_of_inner lo hd (half_pos hd) (half_lt_self hd).le
  refine ⟨D,hD,?_⟩
  intro θ H ht
  obtain ⟨t,G,t0,t1,g0,short⟩ := reduction (H:=H) ht
  obtain ⟨η,M,hη,hM,solve⟩ := uniform_nearby_solver lo ha hb hd le hB hk g0.le t0 t1
  exact ⟨η,M,hη,hM,fun L small inner => solve L small (short small L.valid_patch inner)⟩

end Ricci5.Kummer.RealGeometry
