import Ricci5.KummerAreaCoordinate
import Ricci5.KummerAreaInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In the marked relative coordinate the area increment is a² u.
The derivative below is taken between the fixed weighted Banach
spaces of the reference cut background. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem period_inverse_derivative {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B N : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < B ∧ 0 < N ∧
      ∀ P : BackgroundScale, SmallScale P r →
      (∀ u ∈ closedBall (0:ℝ) (Real.pi/2), ∀ tip side,
        capAreaPeriod P tip side (areaCoordinate u) =
          capAreaPeriod P tip side 1 + P.a^2*u) ∧
      ∃ L : PhysicalSolver P ν α δ B, ∃ T D,
        MetricVariation P L.patch ν α δ B (areaPath P L.patch) (areaJet P L.patch 1) 1 T D ∧
        ‖D‖ ≤ N ∧
        (∀ᶠ u in 𝓝 (0:ℝ), ‖T (areaCoordinate u)‖ ≤ 2*B ∧ ∀ f w,
          MetricEquation (areaPath P L.patch (areaCoordinate u)) w f ↔
            w = T (areaCoordinate u) f) ∧
        HasDerivAt (fun u => T (areaCoordinate u))
          ((1/(2*Real.pi)) • (-((T 1).comp (D.comp (T 1))))) 0 ∧
        ‖deriv (fun u => T (areaCoordinate u)) 0‖ ≤ (1/(2*Real.pi))*(4*B^2*N) := by
  obtain ⟨r,δ,B,N,hr,hd,le,hB,hN,apply⟩ := area_variation lo hi ha hb
  refine ⟨min r capScaleThreshold,δ,B,N,lt_min hr capScaleThreshold_pos,hd,le,hB,hN,?_⟩
  intro P small
  have red {e : ℝ} (h : min r capScaleThreshold ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨L,T,D,var,bound,inv⟩ := apply P (red (min_le_left _ _))
  have chain := areaCoordinate_chain var.derivative
  refine ⟨fun _ hu tip side => (areaCoordinate_period (red (min_le_right _ _)) hu tip side).2,
    L,T,D,var,bound,?_,chain,?_⟩
  · have t := areaCoordinate_deriv.continuousAt.tendsto
    rw [areaCoordinate_zero] at t
    exact t.eventually var.solves
  · rw [chain.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(2*Real.pi))]
    rw [var.derivative.deriv] at inv
    exact mul_le_mul_of_nonneg_left inv (by positivity)

end Ricci5.Kummer.RealGeometry
