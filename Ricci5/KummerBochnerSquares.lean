import Ricci5.KummerBochnerIdentity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Evaluation of the two positive Hermitian contractions in the local
Bochner identity. Only the positive weights of the given frame enter. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm

theorem energy_squares (h : Mat) (w : Vec) (p : C2) (e : Fin 2 → Fin 2 → ℂ) (n : Fin 2 → ℝ)
    (H : ∀ i j, atPoint p (h i j)=∑ k, (n k:ℂ)*e k i*star (e k j)) :
    atPoint p (jetEnergy h w)=((∑ k, ∑ l, n k*n l*Complex.normSq
      (∑ b, ∑ i, star (e k b)*e l i*atPoint p (B b (w i)))) : ℝ) := by
  have hval (i j : Fin 2) : (h i j).val p=∑ k, (n k:ℂ)*e k i*star (e k j) := H i j
  simp only [atPoint_apply,jetEnergy,pair,raise,barJet,Fin.sum_univ_two,add_apply,mul_apply,
    cj_apply,hval,Fin.sum_univ_two,Complex.ofReal_add,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,
    starRingEnd_apply,star_add,star_mul',star_star]
  ring

theorem bochner_nonneg {h : Mat} (m : KahlerVolume h) {w : Vec}
    (hc : curl w=0) (hg : gauge h w=0) (p : C2) (e : Fin 2 → Fin 2 → ℂ) (n : Fin 2 → ℝ)
    (hn : ∀ k, 0≤n k) (H : ∀ i j, atPoint p (h i j)=∑ k, (n k:ℂ)*e k i*star (e k j)) :
    0≤(atPoint p (trace h (pair h w w))).re := by
  have hpos (v : Vec) : 0≤(atPoint p (jetEnergy h v)).re := by
    rw [energy_squares h v p e n H,Complex.ofReal_re]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hn k) (hn l)) (Complex.normSq_nonneg _)
  rw [bochner_identity m hc hg,atPoint_apply,add_apply,Complex.add_re]
  exact add_nonneg (hpos w) (hpos (partner h w))

end Ricci5.Kummer.Wirtinger
