import Ricci5.EguchiHansonInverse
import Ricci5.KummerBochnerSquares

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The norm and scalar Laplacian in the Bochner identity agree with the
dual norm and Kähler trace of the actual, uncut Eguchi–Hanson metric. -/
noncomputable section
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric Wirtinger

def affineCoeffs (u : C2 → C2) (hs : ContDiff ℝ (⊤ : ℕ∞) u) : Vec :=
  let A := pack (fun x => (u x).1) (contDiff_fst.comp hs)
  let D := pack (fun x => (u x).2) (contDiff_snd.comp hs)
  ![A+D*C 2*coord 1*cj (coord 0),D*hfun]

def evaluate (w : Vec) (p v : C2) := (w 0).val p*v.1+(w 1).val p*v.2

theorem evaluate_affine (u : C2 → C2) (hs : ContDiff ℝ (⊤ : ℕ∞) u) (p v : C2) :
    evaluate (affineCoeffs u hs) p v=covalue p (u p) v := by
  simp [evaluate,affineCoeffs,covalue,vertical,coefficient,hfun_val]; ring

private theorem hpoint {a : ℝ} (ha : 0<a) (i j : Fin 2) (p : C2) :
    (inverse a ha i j).val p=∑ k, (frameWeight a p k:ℂ)*
      component (frame p k) i*star (component (frame p k) j) := inverse_frame ha p i j

theorem norm_frame {a : ℝ} (ha : 0<a) (w : Vec) (p : C2) :
    (pair (inverse a ha) w w).val p=((∑ k, frameWeight a p k*
      Complex.normSq (evaluate w p (frame p k))) : ℝ) := by
  simp only [pair,raise,Fin.sum_univ_two,add_apply,mul_apply,cj_apply,hpoint,Fin.sum_univ_two,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,evaluate,
    component,Matrix.cons_val_zero,Matrix.cons_val_one,starRingEnd_apply,star_add,star_mul']
  ring

theorem dualSquare_pair {a : ℝ} (ha : 0<a) (u : C2 → C2) (hs : ContDiff ℝ (⊤ : ℕ∞) u) (p : C2) :
    dualSquare a p (u p)=2*((pair (inverse a ha) (affineCoeffs u hs) (affineCoeffs u hs)).val p).re := by
  rw [norm_frame ha,Complex.ofReal_re,Fin.sum_univ_two]
  have e₀ : evaluate (affineCoeffs u hs) p (horizontal p)=(u p).1 := by
    rw [evaluate_affine,covalue,vertical_horizontal]; simp [horizontal]
  have e₁ : evaluate (affineCoeffs u hs) p alongFibre=(u p).2*(CapMetric.weight p.1:ℂ) := by
    rw [evaluate_affine,covalue,vertical_fibre]; simp [alongFibre]
  change _=2*(_*Complex.normSq (evaluate _ _ (horizontal p))+_*Complex.normSq (evaluate _ _ alongFibre))
  rw [e₀,e₁,Complex.normSq_mul,Complex.normSq_ofReal]
  simp [dualSquare,frameWeight]
  field_simp [(weight_pos p.1).ne',(Q_pos ha p).ne']; ring

theorem trace_frame {a : ℝ} (ha : 0<a) (f : Scalar) (p : C2) :
    (trace (inverse a ha) f).val p=∑ k, (frameWeight a p k:ℂ)*(W false (frame p k) (W true (frame p k) f)).val p := by
  rw [Fin.sum_univ_two (f:=fun k => (frameWeight a p k:ℂ)*(W false (frame p k) (W true (frame p k) f)).val p)]
  rw [mixed_decompose (frame p 0),mixed_decompose (frame p 1)]
  simp only [trace,Fin.sum_univ_two,add_apply,mul_apply,hpoint,C_apply]
  ring

theorem lap_trace {a : ℝ} (ha : 0<a) (f : Scalar) (p : C2) :
    lap a (fun y => (f.val y).re) p=8*((trace (inverse a ha) f).val p).re := by
  rw [trace_frame ha,Fin.sum_univ_two,lap]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mixed_levi]
  simp [frameWeight,frame]
  ring

theorem chart_bochner {a : ℝ} (ha : 0<a) (u : C2 → C2) (hs : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : curl (affineCoeffs u hs)=0) (hg : gauge (inverse a ha) (affineCoeffs u hs)=0) (p : C2) :
    0≤lap a (fun y => dualSquare a y (u y)) p := by
  let w:=affineCoeffs u hs
  let n:=pair (inverse a ha) w w
  have he : (fun y => dualSquare a y (u y))=fun y => ((n+n).val y).re := by
    funext y
    rw [dualSquare_pair ha u hs,add_apply,Complex.add_re]; change 2*(n.val y).re=_
    ring
  have ht : trace (inverse a ha) (n+n)=trace (inverse a ha) n+trace (inverse a ha) n := by
    simp only [trace,Z,B,W_add,mul_add,Finset.sum_add_distrib]
  have hn := bochner_nonneg (inverse_volume ha) hc hg p (fun k => component (frame p k))
    (frameWeight a p) (fun k => (frameWeight_pos ha p k).le) (inverse_frame ha p)
  change 0≤((trace (inverse a ha) n).val p).re at hn
  rw [he,lap_trace ha,ht,add_apply,Complex.add_re]; linarith

end Ricci5.Kummer.EHMaximum
