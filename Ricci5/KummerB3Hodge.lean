import Ricci5.KummerB3ExteriorEnergy

/-! # Harmonicity gives orthogonality to the closure of exact two-forms -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]


namespace Forms
def differential (Y : VectorJet) := Y.d - Y.dᵀ

def testJet (q : NormalData) (Y : VectorJet) : VectorJet where
  val i := ∑ j, q.val i j*Y.val j
  d i k := ∑ j, (q.d i k j*Y.val j+q.val k j*Y.d i j)

theorem test_eq (q : NormalData) (h : q.valᵀ = -q.val) (a : ∀ j, div q.d j=0)
    (Y : VectorJet) : pair q.val (differential Y) = (testJet q Y).d.trace := by
  have k : tensorPair q.val Y.dᵀ = -tensorPair q.val Y.d := by
    rw [← tensor_transpose,transpose_transpose,h,tensor_neg]
  have d : ∑ i, ∑ j, q.d i i j*Y.val j = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul,show (∑ i, q.d i i j)=0 from a j,zero_mul]
  rw [differential,pair,tensor_swap,tensor_sub,tensor_swap Y.d,tensor_swap Y.dᵀ,k]
  change _ = ∑ i, (testJet q Y).d i i
  simp only [testJet,Finset.sum_add_distrib,d,zero_add]
  change _ = tensorPair q.val Y.d
  ring

/-- Smoothness of the two product fields used for Stokes. No divergence
or projection equation is part of this regularity condition. -/
structure Regular (C : Calculus μ) (q : X → NormalData) : Prop where
  energyField : C.vector (fun x => energy (q x))
  integrable : Integrable (fun x => (energy (q x)).d.trace) μ
  testField : ∀ y, C.vector y → C.vector (fun x => testJet (q x) (y x))

theorem coclosed {C : Calculus μ} {q : X → NormalData} (r : Regular C q)
    (h : ∀ x, (q x).valᵀ= -(q x).val) (k : ∀ x, exteriorLap (q x).dd = 0) :
    ∀ᵐ x ∂μ, ∀ j, div (q x).d j = 0 := by
  have b (x) (j) := harmonic_nonneg (q x) (h x) (k x) j
  have e := (integral_eq_zero_iff_of_nonneg (fun x => (sq_nonneg _).trans (b x 0))
    r.integrable).mp (C.stokes _ r.energyField)
  filter_upwards [e] with x hx
  intro j
  have a := b x j
  change (energy (q x)).d.trace = 0 at hx
  rw [hx] at a
  nlinarith

end Forms

/-- H is the Hilbert space of two-forms. In a measurable oriented
orthonormal frame values are defined up to null sets. The ordered-index
factor 1/2 is included in pair. -/
structure FormSpace (μ : Measure X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  val : H → X → Mat
  sub : ∀ h k, val (h-k) =ᵐ[μ] fun x => val h x - val k x
  smul : ∀ (c : ℝ) h, val (c • h) =ᵐ[μ] fun x => c • val h x
  skew : ∀ h, ∀ᵐ x ∂μ, (val h x)ᵀ = -val h x
  eval : ∀ h k, ⟪h,k⟫ = ∫ x, pair (val h x) (val k x) ∂μ
  integrable : ∀ h k, Integrable (fun x => pair (val h x) (val k x)) μ

namespace FormSpace
variable (F : FormSpace μ H) (C : Calculus μ)

/-- The closed subspace used in the variational representative equation. -/
def exacts : Submodule ℝ H :=
  (Submodule.span ℝ {u | ∃ y : X → VectorJet, C.vector y ∧
    F.val u =ᵐ[μ] fun x => Forms.differential (y x)}).topologicalClosure

theorem perpendicular {q : X → NormalData} {v : H}
    (r : Forms.Regular C q) (h : ∀ x, (q x).valᵀ= -(q x).val)
    (k : ∀ x, exteriorLap (q x).dd = 0)
    (e : F.val v =ᵐ[μ] fun x => (q x).val) :
    v ∈ (F.exacts C)ᗮ := by
  let K := (innerSL ℝ v).ker
  have le : F.exacts C ≤ K := by
    apply Submodule.topologicalClosure_minimal _ _ (innerSL ℝ v).isClosed_ker
    apply Submodule.span_le.mpr
    rintro u ⟨y,hy,ey⟩
    change ⟪v,u⟫ = 0
    rw [F.eval]
    refine Eq.trans ?_ (C.stokes _ (r.testField y hy))
    apply integral_congr_ae
    filter_upwards [e,ey,Forms.coclosed r h k] with x hv hu hc
    simp only [hv,hu]
    exact Forms.test_eq _ (h x) hc _
  exact ((F.exacts C).mem_orthogonal' v).mpr fun u hu => le hu

end FormSpace
end Ricci5.Kummer.Projection.Tensor
