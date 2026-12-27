import Ricci5.KummerPrescribedH1
import Ricci5.KummerChartInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! On the prescribed period family each actual weak solution has all
local L² derivative orders on a single patch about each center. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Metric Matrix

theorem prescribed_coulomb_all_orders {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        ∀ g : GaugeMetric,
          (∀ f : Resolved → ℝ, ScalarSmoothOnK3 f → ∀ F : Resolved → Period, SmoothRows F →
            ∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure) (r : Probe),
              (M u).WeakAugmented g (weakForm P w - scalarDifferential P r.val)
                f F ((M u).scalarCoeff f) (harmonicCoeff (relativePeriod a p v) F) ∧
              (M u).LocalChartAllOrders (weakForm P w - scalarDifferential P r.val)) ∧
          (∀ F : Resolved → Period, SmoothRows F →
            ((∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
              (M u).WeakEquation F (weakForm P w) ∧ (M u).WeakCoulomb g (weakForm P w) ∧
              (M u).LocalChartAllOrders (weakForm P w)) ↔
                moment F = 0)) ∧
          ∀ α : Potentials, (∀ i, SmoothCovector (α i)) →
            ∃ (S : Fin 3 → Finset Probe) (w : ∀ i, ↥(S i) → Lp ℝ 2 flatMeasure),
              ∀ i, (M u).WeakEquation ((M u).balancedData A α i) (weakForm P (w i)) ∧
                (M u).WeakCoulomb g (weakForm P (w i)) ∧ (M u).LocalChartAllOrders (weakForm P (w i)) := by
  exact prescribed_coulomb_regular LocalChartAllOrders (fun M _ _ h g _ _ hf _ hu _ _ w =>
    M.chart_system_all_orders h g hf hu w) hc hC

end Ricci5.Kummer.Forms.IndependentMarking
