import Ricci5.KummerA3Reference

/-! # Partition of the true slice pairing and restriction of its commutator -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Ricci5.PeriodMoments
variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {μ : Measure U} [IsFiniteMeasure μ]
variable {b : Box} {α K σ geo : ℝ}

namespace Reference
variable (r : Reference μ b K)

omit [SecondCountableTopology U] [IsFiniteMeasure μ] in
theorem sum (q v : Section U E) (x : AxialPoint) :
    (∫ y, ⟪q (b.t x) (b.z x) y,v (b.t x) (b.z x) y⟫ ∂μ) =
    ∑' j, r.summand q v (r.shell j) x := by
  let := r.finite
  have h := integral_iUnion r.measurable r.disjoint
    (Fibre.finite (μ:=r.ν) (r.applyDual q x) (value (b:=b) v x)).integrableOn
  rw [r.covers,setIntegral_univ] at h
  rw [r.pull,summand,setIntegral_univ]
  exact h

omit [CompactSpace U] [BorelSpace U] [SecondCountableTopology U] [IsFiniteMeasure μ] in
theorem annular (q v : Section U E) (x : AxialPoint)
    (h : ∀ y ∉ r.band, q (b.t x) (b.z x) y = 0) :
    (∫ y, ⟪q (b.t x) (b.z x) y,v (b.t x) (b.z x) y⟫ ∂μ) =
    r.summand q v r.band x := by
  rw [r.pull,summand,setIntegral_univ,summand,←integral_indicator r.cutoff]
  congr 1
  ext y
  by_cases e : y ∈ r.band
  · rw [indicator_of_mem e]
  rw [indicator_of_notMem e]
  simp only [applyDual,dual,ContinuousMap.coe_mk,value,h y e,smul_zero,inner_zero_left]

def FieldBound (q : Section U E) (α M : ℝ) (S : Set U) :=
  ∀ᵐ y ∂r.ν.restrict S, BoxBound b.domain α (fun x => value (b:=b) q x y) (K*M)

def DualBound (q : Section U E) (α M : ℝ) (S : Set U) :=
  ∀ᵐ y ∂r.ν.restrict S, BoxBound b.domain α (fun x => r.applyDual q x y) (K*M)

def pairing {q v : Section U E} {S : Set U} {Q V d : ℝ}
    (volume : r.ν.real S ≤ K*d^4) (h : r.DualBound q α Q S) (e : r.FieldBound v α V S) :
    Pair U E b α K d Q V (r.summand q v S) where
  μ := r.ν
  R := S
  q x := r.applyDual q x
  u x := value (b:=b) v x
  finite := by let := r.finite; exact measure_ne_top _ _
  volume := volume
  dual x _ := (r.applyDual q x).continuous.aestronglyMeasurable
  field x _ := (value (b:=b) v x).continuous.aestronglyMeasurable
  test := h
  section_bound := e
  integral _ _ := rfl

end Reference

end Fibre

end Ricci5.Kummer.MovingCap
