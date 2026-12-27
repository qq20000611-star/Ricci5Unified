import Ricci5.KummerBackgroundGeometry

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact fourth-power defect for an arbitrary intermediate radius.
The parameter s=r²/S can be truncated on a compact set separated
from the vertex, with the same bound on a neighbourhood of the set. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}

open Annular

def excess (t s : ℝ) (z v : C2) : ℝ :=
  let b := flatNorm z
  let Q := momentumN t s b
  let U := increment t s b
  U/b^2 * Complex.normSq (area z v) +
    (b*densitySlope s b-U)/(b*Q)*Complex.normSq (radialLinear z v)

theorem excess_eq {t : ℝ} (ht : 0≤t) (s : ℝ) {z : C2} (hb : 0<flatNorm z) (v : C2) :
    flatEnergy (momentumN t s (flatNorm z)) (densityN t s (flatNorm z)) z v -
      flatNorm v = t * excess t s z v := by
  let b := flatNorm z
  let Q := momentumN t s b
  let U := increment t s b
  have hQ : 0<Q := momentum_posN ht hb s
  have hq : Q-b=t*U := momentum_error ht hb s
  have bn : b ≠ 0 := hb.ne'
  have qn : Q ≠ 0 := hQ.ne'
  have first : Q/b^2-b/b^2=t*(U/b^2) := by rw [← sub_div,hq,mul_div_assoc]
  have second : densityN t s b/Q-1/b=t*((b*densitySlope s b-U)/(b*Q)) := by
    rw [densityN]
    field_simp
    linarith
  rw [← flatEnergy_euclidean hb v]
  change Q/b^2*_+densityN t s b/Q*_-(b/b^2*_+1/b*_)=_
  unfold excess
  dsimp only
  rw [show momentumN t s (flatNorm z)=Q from rfl,show flatNorm z=b from rfl,
    show increment t s b=U from rfl]
  linear_combination Complex.normSq (area z v) * first + Complex.normSq (radialLinear z v) * second

theorem parameter_ceiling {b M : ℝ} (hb : 0<b) (hm : 2<M*b) (t s : ℝ) :
    momentumN t s b=momentumN t (min s M) b ∧ densityN t s b=densityN t (min s M) b := by
  rcases le_total s M with h|h
  · simp only [min_eq_left h,and_self]
  · have hs := hm.trans_le (mul_le_mul_of_nonneg_right h hb.le)
    rw [min_eq_right h,(momentum_flat hb.le hs t).1,(momentum_flat hb.le hm t).1,
      (momentum_flat hb.le hs t).2,(momentum_flat hb.le hm t).2]
    exact ⟨rfl,rfl⟩

theorem cone_excess (P : BackgroundScale) {r : ℝ} (hr : 0<r) {M : ℝ} {z : C2}
    (hb : 0<flatNorm z) (hm : 2<M*flatNorm z) (v : C2) :
    Forms.coneEnergy P (r • z) v - flatNorm v =
      (P.a/r)^4 * excess ((P.a/r)^4) (min (r^2/P.S) M) z v := by
  obtain ⟨hq,hd⟩ := parameter_ceiling hb hm ((P.a/r)^4) (r^2/P.S)
  rw [energy_scale P hr,shellEnergy,hq,hd,excess_eq (by positivity) _ hb]

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
