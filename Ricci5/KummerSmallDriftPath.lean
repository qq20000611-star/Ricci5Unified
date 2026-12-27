import Ricci5.KummerNearbySolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Choose the comparison constant and perturbation radius once, before
specifying the metric path. Only data near the parameter are used. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α δ K B : ℝ}

theorem PhysicalSolver.drift_path (L : PhysicalSolver P ν α δ B)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1) (hk : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ {m : ℝ → ChartMetrics} {t : ℝ},
      (∀ᶠ a in 𝓝 t, NearbyMetric P L.patch α δ η K (m a) ∧
        DriftCompatible P L.patch ν α δ (m a)) →
      ∃ A : ℝ → WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α,
        ∀ᶠ a in 𝓝 t, RepresentsDrift P L.patch ν α δ (m a) (A a) ∧ ‖A a‖ * B ≤ 1/2 := by
  classical
  obtain ⟨C,hC,cmp⟩ := PatchBound.comparison L.valid_patch hd (half_pos hd) lo ha hb
  have hn := L.nonneg
  have dc := driftCost_nonneg (show 0 ≤ 2*K by positivity)
  let b := C * driftCost (2*K) * B
  have b0 : 0 ≤ b := by unfold b; positivity
  let η := (1/2)/(b+1)
  have he : 0 < η := by unfold η; positivity
  have small : C * driftCost (2*K) * η * B ≤ 1/2 := by
    rw [show C * driftCost (2*K) * η * B = η*b by unfold b; ring]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans
      (div_mul_cancel₀ _ (by positivity : b+1 ≠ 0)).le
  refine ⟨η,he,?_⟩
  intro m t near
  let good (a : ℝ) := NearbyMetric P L.patch α δ η K (m a) ∧
    DriftCompatible P L.patch ν α δ (m a)
  have choice (a : ℝ) : ∃ T : WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α,
      good a → RepresentsDrift P L.patch ν α δ (m a) T ∧ ‖T‖ * B ≤ 1/2 := by
    by_cases h : good a
    · have ctl := h.1.control L.valid_patch hd le ha hb he.le
      obtain ⟨T,bound,rep⟩ := ctl.bounded L.valid_patch hd (half_pos hd) (half_lt_self hd)
        ((half_lt_self hd).le.trans le) ha hb he.le (by positivity) hC.le cmp h.2
      exact ⟨T,fun _ => ⟨rep,(mul_le_mul_of_nonneg_right bound hn).trans small⟩⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose A hA using choice
  exact ⟨A,near.mono hA⟩

end Ricci5.Kummer.RealGeometry
