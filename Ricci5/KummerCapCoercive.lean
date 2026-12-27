import Ricci5.KummerCapTestRadius
import Ricci5.KummerCapMatrix

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coercivity of the unit cap dual metric in every centered test frame.
The radius controls the four entries of the inverse matrix, so the
constant is independent of the center, including on the exceptional curve. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Wirtinger HodgeAffine CenteredCap EHMaximum
open Schauder Concentration

private theorem gram_covector (μ : Fin 2 → ℝ) (v : Fin 2 → C2) (w : C2) :
    (∑ i, ∑ j, HodgeAffine.gram μ v i j * component w i * star (component w j)) =
      ((∑ l, μ l * Complex.normSq (covPair w (v l)) : ℝ) : ℂ) := by
  simp only [HodgeAffine.gram,covPair,Fin.sum_univ_two,component,Matrix.cons_val_zero,
    Matrix.cons_val_one,Complex.ofReal_add,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,
    starRingEnd_apply,star_add,star_mul']
  ring

private theorem frame_energy (y w : C2) :
    HodgeOverlap.affineDualSquare 1 y w =
      2 * ∑ l, frameWeight 1 y l * Complex.normSq (covPair w (frame y l)) := by
  let u := HodgeOverlap.toCoframe y w
  have e₀ : covPair w (horizontal y) = u.1 := by
    rw [← HodgeOverlap.coframe_eval,covalue,vertical_horizontal]
    simp [horizontal,u]
  have e₁ : covPair w alongFibre = u.2 * (CapMetric.weight y.1 : ℂ) := by
    rw [← HodgeOverlap.coframe_eval y w alongFibre,covalue,vertical_fibre]
    simp [alongFibre,u]
  rw [Fin.sum_univ_two]
  change EHMaximum.dualSquare 1 y u = 2 * (_ * Complex.normSq (covPair w (horizontal y)) +
    _ * Complex.normSq (covPair w alongFibre))
  rw [e₀,e₁,Complex.normSq_mul,Complex.normSq_ofReal]
  simp [EHMaximum.dualSquare,frameWeight]
  field_simp [(CapMetric.weight_pos y.1).ne',(Q_pos one_pos y).ne']
  ring

private theorem centered_energy (p y w : C2) :
    HodgeOverlap.affineDualSquare 1 y w = 2 * (∑ i, ∑ j, pulledInverse p y i j *
      component ((adapted p).dual w) i * star (component ((adapted p).dual w) j)).re := by
  rw [frame_energy,pulledInverse,gram_covector,Complex.ofReal_re]
  simp only [Frame.pair,relativeFrame,tangent_back]

theorem uniform_cap_coercive :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : C2} {h : ℝ}, h ≤ capTestRadius p →
      ∀ x : E, x ∈ closedBall (0:E) h → ∀ w : C2,
        realSquare ((adapted p).dual w) ≤ C * HodgeOverlap.affineDualSquare 1 (location p x) w := by
  refine ⟨2,by norm_num,?_⟩
  intro p h hd x hx w
  have b := cap_matrix_coercive (H:=pulledInverse p (location p x))
    (capTestRadius_normalized hd hx) ((adapted p).dual w)
  rw [centered_energy p]
  exact b.trans_eq (by ring)

end Ricci5.Kummer.RealGeometry
