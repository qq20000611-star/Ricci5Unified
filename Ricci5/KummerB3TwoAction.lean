import Ricci5.KummerB3TwoLift
import Ricci5.KummerB3MetricData

/-! # The metric density and the two-slot action on the concrete L² space -/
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


namespace TwoForms

def weight (b : Mat) (r : ℝ) : Action where
  toFun := change b r
  map_add' := by intros; simp [change,Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul' := by
    intro c A
    simp only [change,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]
    exact smul_comm _ _ _

def slots (A : Mat) : Action where
  toFun := action A
  map_add' := by intros; simp [action,Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' := by intros; simp [action,smul_add]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {b U : ℝ → X → Mat} {r : ℝ → X → ℝ} {t : ℝ}

theorem operators (μ : Measure X) (f : MetricFrames K X b U r t)
    (k : @Measurable X K _ (borel K) f.key) (sym : ∀ x, (b t x)ᵀ = b t x) :
    ∃ G C : End (Space μ),
      (∀ h, (model μ).val (G h) =ᵐ[μ] fun x => change (b t x) (r t x) ((model μ).val h x)) ∧
      (model μ).Acts C (fun x => U t x*b t x) := by
  have d {W : ℝ → K → Mat} (h : FrameRate.Entries t W) : Continuous (W t) := by
    refine continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun y => ?_
    exact (h i j).cont y |>.comp (f:=fun z : K => (t,z)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have dr : Continuous (f.R t) :=
    continuous_iff_continuousAt.mpr fun y => (f.volume.cont y).comp
      (f:=fun z : K => (t,z)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have db := d f.inverse
  have dv := d f.velocity
  have e := f.local_eq.self_of_nhds
  have a : ∀ x M, Mᵀ = -M →
      (weight (f.B t (f.key x)) (f.R t (f.key x)) M)ᵀ =
      -weight (f.B t (f.key x)) (f.R t (f.key x)) M := by
    intro x M h
    change (change _ _ M)ᵀ = -change _ _ M
    rw [← (e x).1]
    simp only [change,transpose_smul,transpose_mul,sym,h,Matrix.mul_neg,Matrix.neg_mul,smul_neg,
      Matrix.mul_assoc]
  obtain ⟨G,hG⟩ := lift μ f.key k (fun y => weight (f.B t y) (f.R t y))
    (fun A => dr.smul ((db.mul continuous_const).mul db)) a
  have s (y) (A : Mat) (h : Aᵀ = -A) : (slots y A)ᵀ = -slots y A := by
    change (action y A)ᵀ = -action y A
    simp only [action,transpose_add,transpose_mul,transpose_transpose,h,Matrix.neg_mul,Matrix.mul_neg]
    abel
  have dw := dv.mul db
  obtain ⟨C,hC⟩ := lift μ f.key k (fun y => slots (f.V t y * f.B t y))
    (fun A => (dw.mul continuous_const).add (continuous_const.mul dw.matrix_transpose))
    (fun _ => s _)
  refine ⟨G,C,fun h => (hG h).mono fun x z => ?_,fun h => (hC h).mono fun x z => ?_⟩
  · dsimp only
    rw [(e x).1,(e x).2.2]
    exact z
  · dsimp only
    rw [(e x).1,(e x).2.1]
    exact z

end TwoForms
end Ricci5.Kummer.Projection.Tensor

