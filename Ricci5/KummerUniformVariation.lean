import Ricci5.KummerShortTransitions
import Ricci5.KummerJetRegularPath

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The transition estimates fix a common comparison constant and a
common perturbation radius before the background or metric path is chosen. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem uniform_regular_variation {ν α δ B K θ H : ℝ}
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1)
    (hB : 0 ≤ B) (hk : 0 ≤ K) (ht : 0 < θ) (ht' : θ ≤ 1) (hH : 0 ≤ H) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {P : BackgroundScale} (L : PhysicalSolver P ν α δ B),
      P.a ≤ 1 → ShortTransitions P L.patch ν (δ/2) θ H →
      ∀ {m : ℝ → ChartMetrics} {d : ℝ → JetRows} {t : ℝ},
        (∀ᶠ a in 𝓝 t, NearbyMetric P L.patch α δ η K (m a) ∧
          DriftCompatible P L.patch ν α δ (m a)) →
        LipschitzJetDerivative L.patch δ m d t →
        ∃ T D, MetricVariation P L.patch ν α δ B m (d t) t T D ∧
          PatchComparison P L.patch ν α (δ/2) C := by
  classical
  obtain ⟨C, hc, compare⟩ := uniform_comparison_of_transitions hd lo ha hb ht ht' hk hH
  have dc := driftCost_nonneg (show 0 ≤ 2*K by positivity)
  let b := C * driftCost (2*K) * B
  have b0 : 0 ≤ b := by unfold b; positivity
  let η := (1/2)/(b+1)
  have he : 0 < η := by unfold η; positivity
  have small : C * driftCost (2*K) * η * B ≤ 1/2 := by
    rw [show C * driftCost (2*K) * η * B = η*b by unfold b; ring]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans
      (div_mul_cancel₀ _ (by positivity : b+1 ≠ 0)).le
  refine ⟨η, C, he, hc, ?_⟩
  intro P L hp tr m d t near jet
  have cmp : PatchComparison P L.patch ν α (δ/2) C :=
    compare hp L.valid_patch
      (fun y => near.self_of_nhds.1.reference y _ (mem_closedBall_self (half_pos hd).le))
      (half_pos hd) tr
  let good (a : ℝ) := NearbyMetric P L.patch α δ η K (m a) ∧
    DriftCompatible P L.patch ν α δ (m a)
  have choice (a : ℝ) : ∃ A : WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α,
      good a → RepresentsDrift P L.patch ν α δ (m a) A ∧ ‖A‖ * B ≤ 1/2 := by
    by_cases h : good a
    · have ctl := h.1.control L.valid_patch hd le ha hb he.le
      obtain ⟨A, bound, rep⟩ := ctl.bounded L.valid_patch hd (half_pos hd) (half_lt_self hd)
        ((half_lt_self hd).le.trans le) ha hb he.le (by positivity) hc.le cmp h.2
      exact ⟨A, fun _ => ⟨rep, (mul_le_mul_of_nonneg_right bound hB).trans small⟩⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose A hA using choice
  obtain ⟨D, _, variation⟩ := L.variation_of_drift_path lo ha hb hd le
    (jet.variation ha hb) (A:=A) (near.mono hA)
  exact ⟨_, D, variation, cmp⟩

end Ricci5.Kummer.RealGeometry
