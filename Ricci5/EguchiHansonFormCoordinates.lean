import Ricci5.KummerFormDerivative
import Ricci5.EguchiHansonBochnerMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Interpret a coordinate covector as an actual real one-form and
check that the scalar energy is compatible on both affine charts. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

open Wirtinger
variable {a : ℝ}

def onFrame (w : Vec) (p : C2) : C2 :=
  (evaluate w p (horizontal p),(w 1).val p/(CapMetric.weight p.1:ℂ))

theorem covalue_frame (w : Vec) (p v : C2) :
    covalue p (onFrame w p) v=evaluate w p v := by
  have hw : (CapMetric.weight p.1 : ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
  simp only [onFrame,covalue,vertical,evaluate,horizontal]
  field_simp [hw]
  ring

theorem dual_frame_energy (ha : 0<a) (w : Vec) (p : C2) :
    dualSquare a p (onFrame w p)=2*realPair (inverse a ha) w w p := by
  rw [realPair,norm_frame ha,Complex.ofReal_re,Fin.sum_univ_two]
  have h : evaluate w p (horizontal p)=(onFrame w p).1 := rfl
  have k : evaluate w p alongFibre=(onFrame w p).2*(CapMetric.weight p.1:ℂ) := by
    rw [←covalue_frame,covalue,vertical_fibre]
    simp [alongFibre]
  change _=2*(_*Complex.normSq (evaluate _ _ (horizontal p))+_*Complex.normSq (evaluate _ _ alongFibre))
  rw [h,k,Complex.normSq_mul,Complex.normSq_ofReal,dualSquare]
  simp [frameWeight]
  field_simp [(weight_pos p.1).ne',(Q_pos ha p).ne']
  ring

theorem metric_definite (ha : 0<a) (w : Vec) (p : C2)
    (e : realPair (inverse a ha) w w p=0) : ∀ j, (w j).val p=0 := by
  have k := (dualSquare_eq_zero ha (p:=p) (u:=onFrame w p)).mp (by
    rw [dual_frame_energy ha,e,mul_zero])
  have t (v : C2) : evaluate w p v=0 := by rw [←covalue_frame,k]; simp [covalue]
  intro j
  fin_cases j
  · simpa [evaluate] using! t (1,0)
  · simpa [evaluate] using! t (0,1)

def CoordinateAgreement (w : Bool → Vec) : Prop :=
  ∀ i p, p.1≠0 → ∀ v, evaluate (w (!i)) (affineChange p)
    (fderiv ℂ affineChange p v)=evaluate (w i) p v

theorem metric_glue (ha : 0<a) {w : Bool → Vec} (h : CoordinateAgreement w) :
    Compatible (fun i => realPair (inverse a ha) (w i) (w i)) := by
  have g : CovectorsAgree (fun i => onFrame (w i)) := by
    intro i p hp v
    rw [covalue_frame,covalue_frame]
    exact h i p hp v
  intro i p hp
  have k := dualSquare_agrees ha g i p hp
  simp only [dual_frame_energy ha] at k
  exact (mul_left_cancel₀ (show (2:ℝ)≠0 by norm_num)) k

end Ricci5.Kummer.EHMaximum
