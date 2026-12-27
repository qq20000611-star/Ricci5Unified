import Ricci5.KummerB4Components
import Ricci5.KummerB4WeakUniqueness

/-! # Joint continuity in the bilinear operator norm from a finite frame -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]


open ContinuousLinearMap

variable {D : Type*} [TopologicalSpace D] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [FiniteDimensional ℝ V] in
theorem Frame.clm_continuous (a : Frame V ι) {F : D → Lin V E}
    (h : ∀ x, Continuous fun p => F p x) : Continuous F := by
  have j : F = fun p => ∑ i, (a.l i).smulRight (F p (a.e i)) := by
    funext p
    apply ContinuousLinearMap.ext
    intro x
    simpa only [sum_apply,smulRight_apply,map_sum,map_smul] using (congrArg (F p) (a.expand x)).symm
  rw [j]
  exact continuous_finsetSum _ fun i _ => (smulRightL ℝ V E (a.l i)).continuous.comp (h _)

omit [FiniteDimensional ℝ V] in
theorem Frame.form_continuous (a : Frame V ι) {F : D → Form V}
    (h : ∀ x y, Continuous fun p => F p x y) : Continuous F :=
  a.clm_continuous fun x => a.clm_continuous (h x)

namespace Weak
variable [MeasurableSpace V] [BorelSpace V] {μ : MeasureTheory.Measure (Chart V)} [μ.IsAddHaarMeasure]
  {a : Frame V ι} {r : Chart V → Value V} {R S : Chart V → Form V} {Ω : Set (Chart V)}

def Computes (a : Frame V ι) (μ : MeasureTheory.Measure (Chart V)) (Ω : Set (Chart V))
    (r : Chart V → Value V) (R : Chart V → Form V) :=
  Representative a μ Ω r (fun p x y => R p x y)

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem Computes.continuous (h : Computes a μ Ω r R) : Continuous R :=
  a.form_continuous h.2.1

theorem Computes.unique (u : IsOpen Ω) (h : Computes a μ Ω r R) (k : Computes a μ Ω r S) :
    EqOn R S Ω := by
  intro p hp
  have e := Representative.unique u (fun _ _ => rfl) h k hp
  exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y =>
    congrFun (congrFun e x) y
end Weak

end Ricci5.Kummer.Residual
