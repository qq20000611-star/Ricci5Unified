import Ricci5.KummerKahlerSymbol
import Mathlib.Analysis.Calculus.Deriv.Star

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Parameter differentiation in a time-independent Hermitian metric
in holomorphic coordinates. The parameter derivative can be one-sided. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm

variable {h : Mat} {w v : ℝ → Vec} {d e : Vec} {s : Set ℝ} {r : ℝ}

def realPair (h : Mat) (u v : Vec) (p : C2) : ℝ := ((pair h u v).val p).re

theorem realPair_symm (m : KahlerVolume h) (u v : Vec) :
    realPair h u v=realPair h v u := by
  have r : cj (pair h u v)=pair h v u := by
    simp only [pair,raise,Fin.sum_univ_two,cj_add,cj_mul,cj_cj,m.herm]
    ring
  funext p
  unfold realPair
  rw [←r,cj_apply]
  exact Complex.conj_re _ |>.symm

def FormDeriv (w : ℝ → Vec) (d : Vec) (s : Set ℝ) (r : ℝ) : Prop :=
  ∀ i p, HasDerivWithinAt (fun y => (w y i).val p) ((d i).val p) s r

theorem FormDeriv.raised (f : FormDeriv w d s r) (h : Mat) (j) (p : C2) :
    HasDerivWithinAt (fun y => (raise h (w y) j).val p) ((raise h d j).val p) s r := by
  simp only [raise,Fin.sum_univ_two,add_apply,mul_apply]
  exact ((f 0 p).const_mul _).add ((f 1 p).const_mul _)

theorem FormDeriv.paired (f : FormDeriv w d s r) (g : FormDeriv v e s r)
    (h : Mat) (p : C2) : HasDerivWithinAt (fun y => (pair h (w y) (v y)).val p)
      ((pair h d (v r)).val p+(pair h (w r) e).val p) s r := by
  have j (i) := (f.raised h i p).mul (g i p).star
  simp only [pair,Fin.sum_univ_two,add_apply,mul_apply,cj_apply]
  apply (j 0 |>.add (j 1)).congr_deriv
  ring

theorem FormDeriv.real (f : FormDeriv w d s r) (g : FormDeriv v e s r)
    (h : Mat) (p : C2) : HasDerivWithinAt (fun y => realPair h (w y) (v y) p)
      (realPair h d (v r) p+realPair h (w r) e p) s r := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r (f.paired g h p)

theorem FormDeriv.square (f : FormDeriv w d s r) (m : KahlerVolume h) (p : C2) :
    HasDerivWithinAt (fun y => realPair h (w y) (w y) p) (2*realPair h d (w r) p) s r := by
  rw [two_mul]
  have q := f.real f h p
  rwa [realPair_symm m (w r) d] at q


end Ricci5.Kummer.Wirtinger
