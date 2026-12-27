import Ricci5.KummerA3Heat
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # From the pointwise derivatives on one fixed compact support to strong derivatives -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem strong {f g : ℝ → C(U,E)} {D : Set ℝ} (o : IsOpen D) (c : D.OrdConnected)
    (k : Continuous g) (h : ∀ t ∈ D, ∀ y, HasDerivAt (fun x => f x y) (g t y) t)
    {t : ℝ} (m : t ∈ D) : HasDerivAt f (g t) t := by
  have q := intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable t t)
    k.stronglyMeasurable.stronglyMeasurableAtFilter (k.continuousAt (x:=t))
  apply (q.add_const (f t)).congr_of_eventuallyEq
  filter_upwards [o.mem_nhds m] with u hu
  have e : (∫ s in t..u, g s) = f u - f t := by
    apply ContinuousMap.ext
    intro y
    let j := ContinuousMap.evalCLM ℝ (M:=E) y
    change j (∫ s in t..u, g s) = f u y - f t y
    rw [← j.intervalIntegral_comp_comm (k.intervalIntegrable t u)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => h r (c.uIcc_subset m hu hr) y)
      ((j.continuous.comp k).intervalIntegrable t u)
  exact (sub_add_cancel (f u) (f t)).symm.trans (congrArg (· + f t) e.symm)

omit [CompactSpace U] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem continuous {q : ℝ → ℝ → C(U,E)} (h : Continuous q.uncurry) (t : ℝ) :
    Continuous (q t) := h.comp (continuous_const.prodMk continuous_id)

omit [CompactSpace U] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem continuous_time {q : ℝ → ℝ → C(U,E)} (h : Continuous q.uncurry) (z : ℝ) :
    Continuous (fun t => q t z) := h.comp (continuous_id.prodMk continuous_const)

end Fibre

end Ricci5.Kummer.MovingCap
