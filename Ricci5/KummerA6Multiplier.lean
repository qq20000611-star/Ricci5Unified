import Ricci5.KummerA6Uniqueness
import Mathlib.MeasureTheory.Function.L2Space

/-! # Continuous variable coefficients act on spatial L² by bounded operators -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Spatial
open Young Divergence
open scoped RealInnerProductSpace
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure X}

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem point (A : C(X,E →L[ℝ] F)) (x : X) (y : E) :
    ‖A x y‖ ≤ ‖A‖ * ‖y‖ :=
  ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (A.norm_coe_le_norm x) (norm_nonneg y))

theorem mem (A : C(X,E →L[ℝ] F)) (u : Lp E 2 μ) :
    MemLp (fun x => A x (u x)) 2 μ := by
  have w : Continuous (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (Lp.memLp u).of_le_mul
    (w.comp_stronglyMeasurable (A.continuous.stronglyMeasurable.prodMk
      (Lp.stronglyMeasurable u))).aestronglyMeasurable (Eventually.of_forall fun x => point A x _)

def act (A : C(X,E →L[ℝ] F)) (u : Lp E 2 μ) : Lp F 2 μ := (mem A u).toLp _

theorem ae (A : C(X,E →L[ℝ] F)) (u : Lp E 2 μ) :
    ⇑(act A u) =ᵐ[μ] fun x => A x (u x) := (mem A u).coeFn_toLp

theorem act_bound (A : C(X,E →L[ℝ] F)) (u : Lp E 2 μ) : ‖act A u‖ ≤ ‖A‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae A u] with x e
  rw [e]
  exact point A x _

end Spatial

end Ricci5.A6
