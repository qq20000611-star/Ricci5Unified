import Ricci5.KummerKahlerSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A local Bochner identity for the two complex first-order equations.
The weighted divergence of each differentiated covector vanishes. Applying
the same identity to its symplectic partner leaves two Hermitian squares. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger

local instance : IsRightCancelAdd Scalar where
  add_right_cancel _ _ _ h := ext fun p => by
    have e := congrArg (atPoint p) h
    simp only [atPoint_apply,add_apply] at e
    exact add_right_cancel e

def barJet (w : Vec) (b : Fin 2) : Vec := fun i => B b (w i)
def trace (h : Mat) (f : Scalar) := ∑ a, ∑ b, h a b*Z a (B b f)
def jetEnergy (h : Mat) (w : Vec) := ∑ a, ∑ b, h a b*pair h (barJet w b) (barJet w a)

private def fluxDiv (h : Mat) (w : Vec) (j : Fin 2) :=
  ∑ a, ∑ b, h a b*Z a (raise h (barJet w b) j)

private theorem flux_vanish {h : Mat} (m : KahlerVolume h) {w : Vec}
    (hc : curl w=0) (hg : gauge h w=0) (j : Fin 2) : fluxDiv h w j=0 := by
  have hm (b : Fin 2) : Z 1 (B b (w 0))=Z 0 (B b (w 1)) := by
    have he : Z 0 (w 1)=Z 1 (w 0) := sub_eq_zero.mp hc
    calc
      _ = B b (Z 1 (w 0)) := W_comm .. 
      _ = B b (Z 0 (w 1)) := congrArg (B b) he.symm
      _ = _ := (W_comm ..).symm
  have col (i b : Fin 2) := columns_commute m i b j
  simp only [column,Fin.sum_univ_two] at col
  have E : fluxDiv h w j=∑ l, h l j*Z l (gauge h w) := by
    simp only [fluxDiv,raise,barJet,gauge,Fin.sum_univ_two,W_add,W_mul,hm]
    linear_combination (B 0 (w 0))*col 0 0+(B 1 (w 0))*col 0 1+
      (B 0 (w 1))*col 1 0+(B 1 (w 1))*col 1 1
  simp [E,hg]

private theorem derivative_norm {h : Mat} (m : KahlerVolume h) (w : Vec) (b : Fin 2) :
    B b (pair h w w)=pair h (barJet w b) w+pair h (barJet (partner h w) b) (partner h w) := by
  rw [←omega_partner m w w,←omega_partner m (barJet w b) w,
    ←omega_partner m (barJet (partner h w) b) (partner h w),partner_twice m]
  simp only [omega,W_sub,W_mul,barJet,Pi.neg_apply]
  ring

private theorem trace_pair_gradient (h : Mat) (w : Vec) :
    (∑ a, ∑ b, h a b*Z a (pair h (barJet w b) w)) =
      (∑ j, fluxDiv h w j*cj (w j))+jetEnergy h w := by
  simp only [pair,fluxDiv,jetEnergy,Fin.sum_univ_two,W_add,W_mul,W_cj,Bool.not_false,barJet]
  ring

/-- Both terms on the right are squared first derivatives in the inverse metric. -/
theorem bochner_identity {h : Mat} (m : KahlerVolume h) {w : Vec}
    (hc : curl w=0) (hg : gauge h w=0) :
    trace h (pair h w w)=jetEnergy h w+jetEnergy h (partner h w) := by
  have hc' : curl (partner h w)=0 := by rw [curl_partner m,hg,cj_zero]
  have hg' := gauge_partner m hc
  simp only [trace,derivative_norm m,W_add,mul_add,Finset.sum_add_distrib,trace_pair_gradient,
    flux_vanish m hc hg,flux_vanish m hc' hg',zero_mul,Finset.sum_const_zero,zero_add]

/-- The source in the differentiated one-form equations. Its coefficients
involve only the inverse metric, and the derivatives fall on the two rows. -/
def rowFlux (h : Mat) (w : Vec) (j : Fin 2) : Scalar :=
  (∑ l, h l j * Z l (gauge h w)) +
    ∑ b, (h 0 b * h 1 j - h 1 b * h 0 j) * B b (curl w)

private theorem fluxDiv_eq_rowFlux {h : Mat} (m : KahlerVolume h) (w : Vec) (j : Fin 2) :
    fluxDiv h w j = rowFlux h w j := by
  have col (i b : Fin 2) := columns_commute m i b j
  simp only [column, Fin.sum_univ_two] at col
  have swap (a b i : Fin 2) : B b (Z a (w i)) = Z a (B b (w i)) := W_comm ..
  simp only [fluxDiv, rowFlux, raise, barJet, gauge, curl, Fin.sum_univ_two,
    W_add, W_mul, W_sub, swap]
  linear_combination (B 0 (w 0))*col 0 0 + (B 1 (w 0))*col 0 1 +
    (B 0 (w 1))*col 1 0 + (B 1 (w 1))*col 1 1

theorem gauge_partner_eq {h : Mat} (m : KahlerVolume h) (w : Vec) :
    gauge h (partner h w) = -cj (curl w) := by
  have negcurl : curl (-w) = -(curl w) := by
    simp only [curl, Pi.neg_apply, Z, W_neg]
    ring
  have eq := congrArg cj (curl_partner m (partner h w))
  simpa [partner_twice m, negcurl, cj_neg] using eq.symm

/-- Bochner identity for arbitrary smooth coordinate forms, including the
signed error from differentiating both first-order equations. -/
theorem bochner_identity_with_source {h : Mat} (m : KahlerVolume h) (w : Vec) :
    trace h (pair h w w) = jetEnergy h w + jetEnergy h (partner h w) +
      (∑ j, rowFlux h w j * cj (w j)) +
      ∑ j, rowFlux h (partner h w) j * cj (partner h w j) := by
  simp only [trace, derivative_norm m, W_add, mul_add, Finset.sum_add_distrib,
    trace_pair_gradient, fluxDiv_eq_rowFlux m]
  ring

end Ricci5.Kummer.Wirtinger
