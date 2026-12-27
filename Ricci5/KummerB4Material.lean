import Ricci5.KummerB4Frame
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Local domination for differentiating the actual slice moment -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {J U E : Type*} [MeasurableSpace U] [NormedAddCommGroup E] [NormedSpace ℝ E]
open MeasureTheory
variable {μ : Measure U} {r : J → ℝ → J}
  {Q Q' : J → U → Dual E} {f f' : J → U → E}

structure Along (μ : Measure U) (r : J → ℝ → J) (f : J → U → E) : Prop where
  meas : ∀ j, AEStronglyMeasurable (f j) μ
  bound : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, ‖f (r j t) x‖ ≤ C

structure Vary (μ : Measure U) (r : J → ℝ → J) (f f' : J → U → E) : Prop where
  base : Along μ r f
  tangent : Along μ r f'
  origin : ∀ j, r j 0 = j
  derivative : ∀ j, ∀ᶠ t in 𝓝 (0:ℝ), ∀ x,
    HasDerivAt (fun l => f (r j l) x) (f' (r j t) x) t

def component (Q : J → U → Dual E) (f : J → U → E) (j : J) (x : U) := Q j x (f j x)
def pairing (μ : Measure U) (Q : J → U → Dual E) (f : J → U → E) (j : J) :=
  ∫ x, component Q f j x ∂μ

theorem Along.scalar (a : Along μ r Q) (b : Along μ r f) :
    Along μ r (component Q f) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · exact (show Continuous (fun z : Dual E × E => z.1 z.2) by fun_prop).comp_aestronglyMeasurable
      ((a.meas j).prodMk (b.meas j))
  obtain ⟨A,hA,e⟩ := a.bound j
  obtain ⟨B,hB,g⟩ := b.bound j
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  filter_upwards [e,g] with t ht hu
  exact fun x => ((Q _ x).le_opNorm _).trans (mul_le_mul (ht x) (hu x) (norm_nonneg _) hA)

omit [NormedSpace ℝ E] in
theorem Along.integrable [IsFiniteMeasure μ] (a : Along μ r f)
    (e : ∀ j, r j 0 = j) (j : J) : Integrable (f j) μ := by
  obtain ⟨A,_,t⟩ := a.bound j
  exact Integrable.of_bound (a.meas j) A (Eventually.of_forall fun x => by
    simpa only [e] using t.self_of_nhds x)
end Testing

end Ricci5.Kummer.Residual
