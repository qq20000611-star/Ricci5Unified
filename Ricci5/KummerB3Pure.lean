import Ricci5.KummerB3Covariance

/-! # The horizontal linear remainder is a divergence against a TT zero mode -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open MeasureTheory

structure VectorJet where
  val : I → ℝ
  d : Mat

def VectorJet.sub (a b : VectorJet) : VectorJet where
  val i := a.val i - b.val i
  d := a.d-b.d

/-- The closed-manifold integration interface. The realization by a
smooth Riemannian metric is given by `riemannian`. Only the first jets
of globally smooth vector fields enter the integration argument. -/
structure Calculus {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  vector : (X → VectorJet) → Prop
  stokes : ∀ v, vector v → (∫ x, (v x).d.trace ∂μ) = 0

theorem Slice.gsym (m : Slice) : m.γᵀ = m.γ := by
  have e := congrArg Matrix.transpose m.inverse
  rw [transpose_mul,m.sym,transpose_one] at e
  calc
    _ = m.γᵀ*(m.b*m.γ) := by rw [m.inverse,Matrix.mul_one]
    _ = m.γ := by rw [← Matrix.mul_assoc,e,Matrix.one_mul]

def lowerY (u : Point) : Mat := Matrix.of u.a.dY * u.m.γ

theorem gauge_lie (u : Point) : Matrix.of (lie u.m.γ u.a.dY) =
    Ricci5.PeriodMoments.PeriodForm.lie (lowerY u) := by
  ext i j
  simp only [lie,of_apply,Ricci5.PeriodMoments.PeriodForm.lie,Matrix.add_apply,
    transpose_apply,lowerY,Matrix.mul_apply,Finset.sum_add_distrib]
  have e (k) : u.m.γ i k = u.m.γ k i := congrFun (congrFun u.m.gsym k) i
  simp only [e,mul_comm (u.m.γ _ _) (u.a.dY _ _)]

theorem pull_lie (E A : Mat) :
    pull E (Ricci5.PeriodMoments.PeriodForm.lie A) =
      Ricci5.PeriodMoments.PeriodForm.lie (pull E A) := by
  rw [Ricci5.PeriodMoments.PeriodForm.lie,pull_add,Ricci5.PeriodMoments.PeriodForm.lie]
  simp only [pull,transpose_mul,transpose_transpose,Matrix.mul_assoc]

def greenJet (H Z : NormalData) : VectorJet := ⟨H.green Z,H.dGreen Z⟩

def vectorProduct (Z : NormalData) (Y : VectorJet) : VectorJet where
  val i := 2*∑ j, Z.val i j*Y.val j
  d i k := 2*∑ j, (Z.d i k j*Y.val j + Z.val k j*Y.d i j)

theorem vectorProduct_trace {Z : NormalData} (s : Z.valᵀ=Z.val) (d : Z.divergence=0)
    (Y : VectorJet) : (vectorProduct Z Y).d.trace =
      tensorPair (Ricci5.PeriodMoments.PeriodForm.lie Y.d) Z.val := by
  have e : ∑ i, ∑ j, Z.d i i j*Y.val j = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul,show (∑ i, Z.d i i j)=0 from congrFun d j,zero_mul]
  rw [NormalData.lie_pair s]
  change (∑ i, (vectorProduct Z Y).d i i) = _
  simp only [vectorProduct,Finset.sum_add_distrib,← Finset.mul_sum,
    tensorPair,e,zero_add]

/-- The jet of e in an orthonormal normal frame. Its commutator is the
ordinary covariant derivative commutation rule. -/
structure Deformation (R : Curv) where
  data : NormalData
  commute : covariant R data.val data.dd
  sym : data.valᵀ = data.val
  sym2 : ∀ i j, (data.dd i j)ᵀ = data.dd i j

structure Normalization (u : Point) (E : Mat) (R : Curv) where
  h : Deformation R
  Y : VectorJet
  frame : E*Eᵀ = u.m.b
  value : h.data.val = pull E (vertical u.h.h)
  second : h.data.dd = four E (horizontal u.h)
  vector : Y.d = pull E (lowerY u)

namespace Normalization
variable {u : Point} {E : Mat} {R : Curv} (n : Normalization u E R)

def current (Z : NormalData) := (greenJet n.h.data Z).sub (vectorProduct Z n.Y)

theorem equation (r : FlatRicci R) :
    pull E (Matrix.of u.pure) = n.h.data.operator R -
      Ricci5.PeriodMoments.PeriodForm.lie n.Y.d := by
  have eq : Matrix.of u.pure = Matrix.of (principal u.m.b (horizontal u.h)) -
      Matrix.of (lie u.m.γ u.a.dY) := rfl
  rw [eq,pull_sub,natural n.frame,← n.second,principal_is_lap r n.h.data n.h.commute
    n.h.sym n.h.sym2,gauge_lie,pull_lie,n.vector]

theorem green (r : FlatRicci R) {Z : NormalData}
    (sy : Z.valᵀ = Z.val) (div : Z.divergence = 0) (lap : Z.operator R = 0) :
    tensorPair (pull E (Matrix.of u.pure)) Z.val = (n.current Z).d.trace := by
  rw [n.equation r,tensor_sub,current,VectorJet.sub,trace_sub,vectorProduct_trace sy div]
  change _ = (n.h.data.dGreen Z).trace - _
  rw [NormalData.green_trace r,lap,show tensorPair n.h.data.val 0 = 0 by simp [tensorPair],
    sub_zero]

theorem annihilate (r : FlatRicci R) (T : PeriodTest R) {Z : Test}
    (read : pull E Z.Z = T.field.val) :
    Z.eval u.m (Matrix.of u.pure) = (n.current T.field).d.trace := by
  obtain ⟨sy,_,div,lap⟩ := T.properties r
  rw [Test.eval,Test.J,pull_pair n.frame,read,n.green r sy div lap]

end Normalization
end Ricci5.Kummer.Projection.Tensor
