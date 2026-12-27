import Ricci5.KummerA3MaterialSlab

/-! # The material tests and fields have the strong derivatives of the multiplier formula -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable {s : Slab} {q qt qz qzz : Section U E}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def push (s : Slab) (l : C(U,E) →L[ℝ] H) (v : Section U E) :
    Field H := fun t z => l (prolong s v t z)

theorem Rates.strong (r : Rates s q qt qz qzz) (l : C(U,E) →L[ℝ] H) :
    Motion s (push s l q) (push s l qt) (push s l qz) (push s l qzz) where
  cont := l.continuous.comp (prolong_cont s r.cont)
  time_cont := l.continuous.comp (prolong_cont s r.time_cont)
  periodic t ht z := by
    apply congrArg l
    apply ContinuousMap.ext
    intro y
    simpa only [prolong,clip_open s ht] using r.periodic t ht z y
  regular t _ := l.continuous.comp (continuous (prolong_cont s r.second_cont) t)
  first t ht z := by
    apply l.hasFDerivAt.comp_hasDerivAt
    apply Fibre.strong isOpen_univ inferInstance
      (continuous (prolong_cont s r.first_cont) t) _ (mem_univ z)
    intro u _ y
    simpa only [prolong,clip_open s ht] using r.first t ht u y
  second t ht z := by
    apply l.hasFDerivAt.comp_hasDerivAt
    apply Fibre.strong isOpen_univ inferInstance
      (continuous (prolong_cont s r.second_cont) t) _ (mem_univ z)
    intro u _ y
    simpa only [prolong,clip_open s ht] using r.second t ht u y
  time t ht z := by
    apply l.hasFDerivAt.comp_hasDerivAt
    apply Fibre.strong isOpen_Ioo inferInstance
      (continuous_time (prolong_cont s r.time_cont) z) _ ht
    intro u hu y
    have e : (fun x => prolong s q x z y) =ᶠ[𝓝 u] fun x => q x z y := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      rw [prolong,clip_open s hx]
    rw [prolong,clip_open s hu]
    exact (r.time _ hu _ y).congr_of_eventuallyEq e

end Fibre

end Ricci5.Kummer.MovingCap
