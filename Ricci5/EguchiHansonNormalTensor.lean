import Ricci5.EguchiHansonNormalMatrix
import Ricci5.EguchiHansonPointwiseObservation

/-! A regular lift of the actual tensor and its first covariant jet
supplies every flux hypothesis used in the static and ancient theorems. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms
variable {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}

open AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame Ricci5.Kummer.CapHeat Ricci5.CapMoments

variable {T : Field}
def NormalTensor.deltaLift (r : NormalTensor a T) (z : Space4) : Space4 :=
  fun j => ∑ i, (r.covariant i).val z j i

def NormalTensor.mixedFlux {P : Field} (left : NormalTensor a P) (r : NormalTensor a T) :
    NormalFlux a (flux P (delta a T)) where
  lift := flux left.tensor.val r.deltaLift
  diff := by
    have dc (j : Fin 4) : ContDiff ℝ 1 (fun z => r.deltaLift z j) := by
      unfold deltaLift
      exact ContDiff.sum fun i _ => (r.covariant i).smooth j i
    intro i
    simp only [flux,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    exact ContDiff.sum fun j _ => ((left.tensor.smooth j i).of_le (by norm_num)).mul (dc j)
  represents := by
    intro y m
    have e : delta a T (coords y)=r.deltaLift (normalPoint a y) := by
      funext k
      simp only [delta,deltaLift]
      simp_rw [fun i => (r.covariant i).agrees y m]
    rw [flux,left.tensor.agrees y m,e]
    rfl
  phi := by
    intro s hs t ht q hq
    funext j
    simp only [angularField,flux,Matrix.mulVec,dotProduct,deltaLift]
    simp_rw [left.tensor.phi s hs t ht q hq,fun i => (r.covariant i).phi s hs t ht q hq]
  psi := by
    intro s hs t ht p hp
    funext j
    simp only [angularField,flux,Matrix.mulVec,dotProduct,deltaLift]
    simp_rw [left.tensor.psi s hs t ht p hp,fun i => (r.covariant i).psi s hs t ht p hp]

def NormalTensor.toFlux (r : NormalTensor a T) : NormalFlux a (rawFlux a T) := r.mixedFlux r

theorem NormalTensor.regularity (r : NormalTensor a (chartTensor a Q))
    (ha : 0<a) (h : ∀ i, CompactPair a (Q i) (U i) (B i)) : TensorRegularity a Q := by
  let f (i) := r.project ha h i
  have sm (i) (y) (m : y∈regularBox a) := (f i).tensor.c2 m
  exact ⟨sm,fun i => (f i).toFlux.box ha,fun i => (f i).toFlux.int ha (sm i)⟩

theorem NormalTensor.stationary (r : NormalTensor a (chartTensor a Q))
    (ha : 0<a) (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    (eq : ∀ y∈regularBox a, tensorLichnerowicz a (chartTensor a Q) (coords y)=0) :
    (∀ x∈inside, inAdaptedFrame Q x=tensorMode a (periodVector B) (point a x.1 x.2)) ∧
    (∀ y∈chart a, tensorLichnerowicz a (tensorMode a (periodVector B)) y=0) :=
  stationary_tensor ha (r.regularity ha h) h eq

theorem NormalTensor.past_zero {μ : Measure OpenChart} [μ.IsOpenPosMeasure] {c τ z : ℝ}
    {v : Profile OpenChart Columns} (r : NormalTensor a (chartTensor a Q))
    (ha : 0<a) (hc : 0<c) (p : AncientDerivatives μ c τ v)
    (bound : ∀ x, ∃ M, ∀ t≤τ, ∀ z, ‖v t z x‖≤M)
    (con : Continuous (v τ z)) (rep : v τ z=assemble Q)
    (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    (eq : heatEquationAt a Q (c • p.uzz τ z-p.ut τ z))
    (limits : ∀ i, MaterialLimit μ (modeField a i) (v τ z)) : v τ z=0 :=
  pointwise_past_zero ha hc p bound con rep (r.regularity ha h) h eq limits

end Ricci5.EguchiHanson.Link
