import Ricci5.KummerB3Component

/-! # Testing arbitrary variations and cancelling the transverse operator -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

variable {m : Marking μ H ι κ} {q : PeriodPath m}
omit [DecidableEq κ] in
theorem pair_weighted (S A : Mat) (B : κ → Mat) (β : κ → ℝ) :
    tensorPair S (J A (∑ j, β j • B j)) = ∑ j, β j * tensorPair S (J A (B j)) := by
  rw [J,transpose_sum]
  simp only [transpose_smul,Matrix.mul_sum,Matrix.mul_smul]
  let t : Mat →ₗ[ℝ] ℝ := {
    toFun := tensorPair S
    map_add' := fun a b => by
      rw [tensor_swap S,tensor_add,tensor_swap a,tensor_swap b]
    map_smul' := fun c a => Forms.pair_smul c S a }
  change t _ = _
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

namespace Marking
variable (m : Marking μ H ι κ) (i : ι) (β : κ → ℝ)

/-- By uniqueness and linearity of the harmonic representative, this
is the representative of b−Σ Q(b,p_i)e_i. -/
def negativeSum (x : X) := ∑ j, β j • quaternionMatrix ((m.minus j).b x)
def tensor (x : X) := J (rightQuaternion ((m.plus i).a x)) (m.negativeSum β x)
def applyTo (U : X → Mat) (x : X) := tensorPair (U x) (m.tensor i β x)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem expand (U : X → Mat) (x : X) :
    m.applyTo i β U x = ∑ j, β j*m.integrand U i j x :=
  pair_weighted _ _ (fun j => quaternionMatrix ((m.minus j).b x)) β

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem integrate {U : X → Mat} (r : ∀ j, Integrable (m.integrand U i j) μ) :
    Integrable (m.applyTo i β U) μ ∧
    component i β (m.variation U) = (-1/2:ℝ)*(∫ x, m.applyTo i β U x ∂μ) := by
  have e := funext (m.expand i β U)
  rw [e]
  have h : ∀ j ∈ (Finset.univ : Finset κ),
      Integrable (fun x => β j * m.integrand U i j x) μ := fun j _ => (r j).const_mul _
  refine ⟨integrable_finsetSum _ h,?_⟩
  simp only [component,variation,of_apply,integral_finsetSum _ h,integral_const_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Marking

variable {u : X → Point} {Z : X → Test} {i : ι} {β : κ → ℝ}
variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- E need not have any axial regularity. Its columns are orthonormal at
the one observation point. Smoothness of the Green currents is intrinsic. -/
structure Testing (m : Marking μ H ι κ) (u : X → Point) (Z : X → Test)
    (i : ι) (β : κ → ℝ) where
  E : X → Mat
  normal : ∀ x, Normalization (u x) (E x) (m.Y.R x)
  test : ∀ x, pull (E x) (Z x).Z = m.tensor i β x
  smooth : ∀ j, m.D.vector (fun x => (normal x).current (m.test i j x).field)
  regular : ∀ j, Continuous (fun x => ((normal x).current (m.test i j x).field).d.trace)

namespace Testing
variable (h : Testing m u Z i β)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
theorem pairing (U : X → Mat) :
    (fun x => (Z x).eval (u x).m (U x)) =
      m.applyTo i β (fun x => pull (h.E x) (U x)) := by
  funext x
  rw [Test.eval,Test.J,pull_pair (h.normal x).frame,h.test]
  rfl

include h in
omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem pure :
    Integrable (fun x => (Z x).eval (u x).m (.of (u x).pure)) μ ∧
    (∫ x, (Z x).eval (u x).m (.of (u x).pure) ∂μ) = 0 := by
  let f (j) (x) := ((h.normal x).current (m.test i j x).field).d.trace
  have eq : (fun x => (Z x).eval (u x).m (.of (u x).pure)) =
      fun x => ∑ j, β j*f j x := by
    rw [h.pairing]
    funext x
    rw [m.expand]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨sy,_,div,lap⟩ := (m.test i j x).properties (m.Y.flat x)
    exact congrArg (β j * ·) ((h.normal x).green (m.Y.flat x) sy div lap)
  have k : ∀ j ∈ (Finset.univ : Finset κ), Integrable (fun x => β j*f j x) μ :=
    fun j _ => ((h.regular j).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  rw [eq]
  refine ⟨integrable_finsetSum _ k,?_⟩
  rw [integral_finsetSum _ k]
  apply Finset.sum_eq_zero
  intro j _
  rw [integral_const_mul,show (∫ x, f j x ∂μ) = 0 from m.D.stokes _ (h.smooth j),mul_zero]

end Testing
end Ricci5.Kummer.Projection.Tensor
