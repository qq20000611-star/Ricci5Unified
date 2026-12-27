import Ricci5.KummerA3MaterialHilbert

/-! # Freezing the integration density and the dyadic shells at the centre of each box -/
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

/-- The fixed material measure is μ. The measure ν is the slice measure
    at the centre of this box. Only the dual section picks up a Jacobian.
    All estimates and pairwise differences are taken on this one partition. -/
structure Reference (μ : Measure U) (b : Box) (K : ℝ) where
  ν : Measure U
  finite : IsFiniteMeasure ν
  jac : C(U,ℝ)
  change : ∀ f : U → ℝ, Continuous f → (∫ x, f x ∂μ) = ∫ x, jac x * f x ∂ν
  shell : ℕ → Set U
  measurable : ∀ j, MeasurableSet (shell j)
  disjoint : Pairwise (Function.onFun Disjoint shell)
  covers : (⋃ j, shell j) = univ
  volume : ∀ j, ν.real (shell j) ≤ K*(b.radius j)^4
  band : Set U
  cutoff : MeasurableSet band
  annulus : ν.real band ≤ K*b.R^4

namespace Reference
variable (r : Reference μ b K)

def dual (q : C(U,E)) : C(U,E) := ⟨fun y => r.jac y • q y,by fun_prop⟩

def value (q : Section U E) (x : AxialPoint) := q (b.t x) (b.z x)
def applyDual (q : Section U E) (x : AxialPoint) := r.dual (value (b:=b) q x)

def summand (q v : Section U E) (S : Set U) (x : AxialPoint) :=
  ∫ y in S, ⟪r.applyDual q x y,value (b:=b) v x y⟫ ∂r.ν

omit [CompactSpace U] [BorelSpace U] [SecondCountableTopology U] [IsFiniteMeasure μ] in
theorem pull (q v : Section U E) (x : AxialPoint) :
    (∫ y, ⟪q (b.t x) (b.z x) y,v (b.t x) (b.z x) y⟫ ∂μ) =
    r.summand q v univ x := by
  rw [r.change _ (by fun_prop),summand,setIntegral_univ]
  simp only [applyDual,dual,ContinuousMap.coe_mk,real_inner_smul_left,value]

end Reference

end Fibre

end Ricci5.Kummer.MovingCap
