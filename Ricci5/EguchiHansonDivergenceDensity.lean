import Ricci5.EguchiHansonVolumeDivergence
import Ricci5.EguchiHansonBoxMeasure
import Ricci5.EguchiHansonOpenBox

/-! The actual frame divergence equals an ordinary coordinate
divergence after multiplication by the metric density. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

variable {a : ℝ} {x : Space4} {V : VField}

def densitized (a : ℝ) (V : VField) (x : Space4) := densityFrame a x *ᵥ V x

def boxFlux (a : ℝ) (V : VField) (p : Fin 4) (y : EulerShell) :=
  densitized a V (coords y) p
def boxGrad (a : ℝ) (V : VField) (p : Fin 4) (y : EulerShell) :=
  partialDeriv (fun z => densitized a V z p) p (coords y)

theorem densitized_diff (ha : 0<a) (hx : x∈chart a) (v : VD V x) : VD (densitized a V) x := by
  intro p
  simp only [densitized,Matrix.mulVec,dotProduct]
  exact DifferentiableAt.fun_sum (fun i _ => (density_diff ha hx p i).mul (v i))

theorem dir_expand (a : ℝ) (i : Fin 4) (f : Space4 → ℝ) (x : Space4) :
    dir a i f x=∑ p, frameDirection a x i p*partialDeriv f p x := by
  have e : frameDirection a x i=∑ p, frameDirection a x i p • (Pi.single p 1 : Space4) := by
    funext q
    simp [Finset.sum_apply,Pi.single_apply]
  unfold dir
  conv_lhs => rw [e,map_sum]
  simp only [map_smul,smul_eq_mul,partialDeriv]

theorem product_density (ha : 0<a) (hx : x∈chart a) (v : VD V x) (p : Fin 4) :
    partialDeriv (fun z => densitized a V z p) p x=
      (∑ i, partialDeriv (fun z => densityFrame a z p i) p x*V x i)+
      ∑ i, rho x*(frameDirection a x i p*partialDeriv (fun z => V z i) p x) := by
  unfold densitized Matrix.mulVec dotProduct
  rw [partial_sum_at (f:=fun i z => densityFrame a z p i*V z i)
    (fun i => (density_diff ha hx p i).mul (v i))]
  simp_rw [partial_mul_at (density_diff ha hx p _) (v _),density_direction ha hx,mul_assoc]
  rw [Finset.sum_add_distrib]

theorem divergence_density (ha : 0<a) (hx : x∈chart a) (v : VD V x) :
    rho x*divergence a V x=∑ p, partialDeriv (fun z => densitized a V z p) p x := by
  simp_rw [product_density ha hx v]
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm
    (f:=fun p i => rho x*(frameDirection a x i p*partialDeriv (fun z => V z i) p x))]
  simp_rw [←Finset.sum_mul,density_div ha hx,←Finset.mul_sum,←dir_expand]
  simp only [divergence,vecNabla,Pi.add_apply,Matrix.mulVec,dotProduct,Finset.sum_add_distrib,mul_add]
  conv_rhs => rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]

end Ricci5.EguchiHanson.AngularForms.FrameJet
