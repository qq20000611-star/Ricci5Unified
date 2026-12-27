import Ricci5.KummerPartnerFlux
import Ricci5.KummerFormDerivative
import Ricci5.EguchiHansonBochnerMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The inhomogeneous Bochner formula in the two holomorphic coordinates.
The transverse second-order term is the differentiated gauge and curl,
contracted with the inverse metric. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

open Wirtinger
variable {a c : ℝ}

theorem jet_nonneg (ha : 0<a) (w : Vec) (p : C2) :
    0≤((jetEnergy (inverse a ha) w).val p).re := by
  change 0≤(atPoint p (jetEnergy (inverse a ha) w)).re
  rw [energy_squares _ _ p (fun i => component (frame p i)) (frameWeight a p)
    (inverse_frame ha p),Complex.ofReal_re]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (frameWeight_pos ha p k).le (frameWeight_pos ha p l).le)
      (Complex.normSq_nonneg _)

theorem metric_nonneg (ha : 0<a) (w : Vec) (p : C2) :
    0≤realPair (inverse a ha) w w p := by
  rw [realPair,norm_frame ha,Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (frameWeight_pos ha p i).le
    (Complex.normSq_nonneg _)

theorem lap_form_bound (ha : 0<a) (w : Vec) (p : C2) :
    16*((work (inverse a ha) w).val p).re ≤ lap a (realPair (inverse a ha) w w) p := by
  unfold realPair
  rw [lap_trace ha,bochner_work (inverse_volume ha) w]
  simp only [add_apply,Complex.add_re,cj_apply,Complex.star_def,Complex.conj_re]
  linarith only [jet_nonneg ha w p,jet_nonneg ha (partner (inverse a ha) w) p]

/-- Coordinate form of the product equation after raising the free covector index. -/
def RowEquation (h : Mat) (c : ℝ) (w d b : Vec) : Prop :=
  ∀ j p, (raise h d j).val p=(c:ℂ)*(raise h b j).val p+8*(rowFlux h w j).val p

theorem row_pair {h : Mat} {w d b : Vec} (e : RowEquation h c w d b) (p : C2) :
    realPair h d w p=c*realPair h b w p+8*((work h w).val p).re := by
  have r : (pair h d w).val p=(c:ℂ)*(pair h b w).val p+8*(work h w).val p := by
    unfold RowEquation at e
    simp only [pair,work,Fin.sum_univ_two,add_apply,mul_apply,e]
    ring
  unfold realPair
  rw [r]
  simp [Complex.mul_re]

theorem row_subheat (ha : 0<a) (hc : 0≤c) {w d b : Vec}
    (e : RowEquation (inverse a ha) c w d b) (v : Vec) (p : C2) :
    2*realPair (inverse a ha) d w p≤
    c*(2*(realPair (inverse a ha) b w p+realPair (inverse a ha) v v p))+
    lap a (realPair (inverse a ha) w w) p := by
  rw [row_pair e]
  linarith only [lap_form_bound ha w p,mul_nonneg hc (metric_nonneg ha v p)]


end Ricci5.Kummer.EHMaximum
