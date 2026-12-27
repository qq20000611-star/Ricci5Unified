import Ricci5.KummerB4Test

/-! # Weak testing commutes with a continuous parameter and finite sums -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] {Ω : Set Y}

namespace Test
variable (T : Test Ω)
omit [FiniteDimensional ℝ Y] in
theorem sum {f : ι → Y → ℝ} (h : ∀ i, Continuous (f i)) :
    T.read μ (fun x => ∑ i, f i x) = ∑ i, T.read μ (f i) := by
  simp only [read,Finset.sum_mul]
  exact integral_finsetSum _ (fun i _ => T.integrable (h i))

omit [FiniteDimensional ℝ Y] [NormedSpace ℝ Y] in
theorem integral_cont {f : ℝ → Y → ℝ} {u : Y → ℝ}
    (h : Continuous (Function.uncurry f)) (e : Continuous u) (k : HasCompactSupport u) :
    Continuous (fun l => ∫ p, f l p*u p ∂μ) := by
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (f:=fun l p => f l p*u p)
    (show IsCompact (tsupport u) from k)
    (h.mul (e.comp continuous_snd)).continuousOn (fun _ x _ b => by
      rw [image_eq_zero_of_notMem_tsupport b,mul_zero])

omit [FiniteDimensional ℝ Y] in
theorem read_cont {f : ℝ → Y → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous (fun l => T.read μ (f l)) := integral_cont h T.smooth.continuous T.compact

omit [FiniteDimensional ℝ Y] in
theorem parts_cont (v : Y) {f : ℝ → Y → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous (fun l => T.byParts μ v (f l)) :=
  (integral_cont h (T.dx_cont v) (T.dx_compact v)).neg
end Test
end Weak

end Ricci5.Kummer.Residual
