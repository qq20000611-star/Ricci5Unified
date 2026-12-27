import Ricci5.EguchiHansonRoughHomothety
import Ricci5.EguchiHansonLimitRigidity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Complex affine coefficients of genuine one-forms meet the real
coordinate convention of the rough operator. No factor of two is
inserted in taking the real part of the covector. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

open LocalMetric.ShiftedSlice HodgeAffine HodgeOverlap

def coeff (u : C2) : R := ![u.1.re,-u.1.im,u.2.re,-u.2.im]

def asReal (w : C2 → C2) (x : R) : R := coeff (w (coord.symm x))

theorem coeff_apply (u v : C2) :
    coeff u ⬝ᵥ coord v=(covPair u v).re := by
  change _ ⬝ᵥ ![v.1.re,v.1.im,v.2.re,v.2.im]=_
  simp [coeff,dotProduct,Fin.sum_univ_four,covPair,
    Complex.mul_re]
  ring

theorem coeff_injective : Function.Injective coeff := by
  intro u v h
  have e (i : Fin 4) := congrFun h i
  apply Prod.ext
  · exact Complex.ext (e 0) (neg_injective (e 1))
  · exact Complex.ext (e 2) (neg_injective (e 3))

theorem coeff_cont : Continuous coeff := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [coeff] <;> fun_prop

theorem asReal_smooth {w : C2 → C2} (hw : ContDiff ℝ 2 w) (j : Fin 4) :
    ContDiff ℝ 2 (fun x => asReal w x j) := by
  have u := contDiff_fst.comp (hw.comp coord.symm.contDiff)
  have v := contDiff_snd.comp (hw.comp coord.symm.contDiff)
  fin_cases j
  · exact Complex.reCLM.contDiff.comp u
  · exact (Complex.imCLM.contDiff.comp u).neg
  · exact Complex.reCLM.contDiff.comp v
  · exact (Complex.imCLM.contDiff.comp v).neg

theorem asReal_overlap {w : Bool → C2 → C2} (hw : Agree w) :
    Overlap (fun i => asReal (w i)) := by
  intro i p hp v
  have h := coframe_agree hw i p hp v
  simp only [coframe_eval] at h
  simp only [asReal,ContinuousLinearEquiv.symm_apply_apply,coeff_apply,h]

theorem quad_coeff (u v : C2) :
    quad (coord v) (fun i j => coeff u i * coeff u j) = (covPair u v).re^2 := by
  rw [← coeff_apply,quad,pow_two,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem length_affine (ha : 0<a) (w : C2 → C2) (p : C2) :
    lengthSq a (asReal w) p = affineDualSquare a p (w p) := by
  simp only [lengthSq,Bochner.pair,Bochner.contract,asReal,
    ContinuousLinearEquiv.symm_apply_apply,affineDualSquare,dualSquare_frame,coframe_eval]
  rw [trace_planes ha p (fun i j => coeff (w p) i * coeff (w p) j)]
  simp only [inPlane,quad_coeff,horWeight,vertWeight]

end Ricci5.Kummer.EHMaximum.RealChart
