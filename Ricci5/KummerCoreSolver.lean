import Ricci5.KummerShellCapTransitions

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All shell and window changes of coordinates are uniform for valid
atlases. Only the frozen core tests remain in the transition hypothesis. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine Annular
open LocalMetric LocalMetric.ShiftedSlice Schauder.SecondOrder

def CoreTest : LocalPatch → Prop
  | .core .. => True
  | _ => False

def CoreTransitions (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν s θ H : ℝ) : Prop :=
  ∀ (b : Tip) (i : Bool) (a : C2) (h : ℝ), 0 < h → h ≤ 1 → Admissible P h (.core b i a) →
    ∀ j, ∀ x ∈ closedBall (0:E) h, ∀ z ∈ closedBall (0:E) h, x ≠ z → ‖x-z‖ < θ*h →
      ReadsPair P p ν s H (.core b i a) h j x z

theorem noncore_transitions {ν δ s : ℝ} (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s) (le : s ≤ δ) :
    ∃ θ H : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < H ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) → ∀ c h, 0 < h → h ≤ 1 → Admissible P h c →
      ∀ j, ∀ x ∈ closedBall (0:E) h, ∀ z ∈ closedBall (0:E) h, ‖x-z‖ < θ*h →
        ¬ CoreTest c → ReadsPair P p ν s H c h j x z := by
  obtain ⟨D,r,M,hD,hr,r1,hM,out⟩ := outer_transitions lo hd hs le
  obtain ⟨θ,H,ht,_,shell⟩ := shell_cap_transitions lo hd hs hD
  refine ⟨min r θ,max M H,lt_min hr ht,(min_le_left _ _).trans r1,
    hM.trans_le (le_max_left _ _),?_⟩
  intro P p small valid c h hh one ad j x hx z hz close nc
  by_cases inner : InnerTest P p D c x
  · have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    cases c with
    | core => exact (nc trivial).elim
    | window => exact inner.elim
    | shell =>
      exact (shell valid hh one ad j x hx z hz size inner).mono hs.le (le_max_right _ _)
  · have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
    exact (out small valid c h hh one ad j x hx z hz size inner).mono hs.le (le_max_left _ _)

theorem short_of_core {ν δ s θ H : ℝ} (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s)
    (le : s ≤ δ) (ht : 0 < θ) :
    ∃ t G : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < G ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      CoreTransitions P p ν s θ H → ShortTransitions P p ν s t G := by
  obtain ⟨r,M,hr,r1,hM,out⟩ := noncore_transitions lo hd hs le
  refine ⟨min r θ,max M H,lt_min hr ht,(min_le_left _ _).trans r1,
    hM.trans_le (le_max_left _ _),?_⟩
  intro P p small valid core c h hh one ad j x hx z hz ne close
  by_cases test : CoreTest c
  · have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    cases c with
    | core b i a =>
      exact (core b i a h hh one ad j x hx z hz ne size).mono hs.le (le_max_right _ _)
    | window => exact test.elim
    | shell => exact test.elim
  · have size := close.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
    exact (out small valid c h hh one ad j x hx z hz size test).mono hs.le (le_max_left _ _)

theorem core_nearby_solver {ν α δ B K θ H : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1) (hB : 0 ≤ B) (hk : 0 ≤ K)
    (ht : 0 < θ) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ {P : BackgroundScale} (L : PhysicalSolver P ν α δ B),
      P.a ≤ 1 → CoreTransitions P L.patch ν (δ/2) θ H →
      ∀ {ε : ℝ} {m : ChartMetrics}, 0 ≤ ε → ε ≤ η →
      NearbyMetric P L.patch α δ ε K m → DriftCompatible P L.patch ν α δ m →
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*ε ∧ ∀ f u, MetricEquation m u f ↔ u = T f := by
  obtain ⟨t,G,t0,t1,g0,short⟩ := short_of_core (H:=H) lo hd (half_pos hd) (half_lt_self hd).le ht
  obtain ⟨η,M,hη,hM,solve⟩ := uniform_nearby_solver lo ha hb hd le hB hk g0.le t0 t1
  exact ⟨η,M,hη,hM,fun L small core => solve L small (short small L.valid_patch core)⟩

end Ricci5.Kummer.RealGeometry
