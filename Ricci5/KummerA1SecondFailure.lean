import Ricci5.KummerA1SecondRate

/-! # Failure of uniform control of the differentiated geodesic second jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

theorem slope_limit (p : Fraction a) (v : 0 < ε) :
    Tendsto (fun s : ℝ => X 0 (Dt (secondEntry (slopeMetric a ε))) (pin (-s) 0))
      (𝓝[>] 0) atTop := by
  have h := tendsto_rpow_neg_nhdsGT_zero (show (a-1)/2<0 by linarith [p.lt])
  have m := p.next
  refine (h.const_mul_atTop (show 0 < ε*((1+a)/2) by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s e
  have u : pin (-s) 0 ∈ past := neg_neg_of_pos (show 0 < s from e)
  have r := second_rate a ε u
  simpa [center,seconds,pin] using r.symm

theorem slope_unbounded (p : Fraction a) (v : 0 < ε) (s : S < 0) (l : 0 < L) :
    ¬ B (cyl S 0 L) (X 0 (Dt (secondEntry (slopeMetric a ε)))) := by
  rintro ⟨C,_,h⟩
  have t := (slope_limit p v).eventually (eventually_gt_atTop C)
  have w : ∀ᶠ r : ℝ in 𝓝[>] 0, r < -S :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (neg_pos.mpr s))
  obtain ⟨r,d,b,u⟩ := (t.and (w.and self_mem_nhdsWithin)).exists
  have m : pin (-r) 0 ∈ cyl S 0 L :=
    pin_in ⟨by linarith,neg_neg_of_pos (show 0 < r from u)⟩ (by simpa using l)
  exact not_lt_of_ge ((le_abs_self _).trans (h _ m)) d

def SecondFailure (a : ℝ) (G : MF Ix) :=
  ∀ S ∈ Ioo (-1:ℝ) 0, (∃ L, 0 < L ∧ ∃ φ, RegularChart S 0 1 L a G (sp 0) standard φ) ∧
    (∀ L > (0:ℝ), ¬ B (cyl S 0 L) (X 0 (Dt (secondEntry G))))

theorem second_counterexample (p : Fraction a) :
    ∃ G, Invariant unitCyl a 3 G ∧ SecondFailure a G := by
  obtain ⟨ε,u,g⟩ := slope_exists p
  exact ⟨_,g,fun _ t => ⟨fixed_chart p t.1 g,fun _ l => slope_unbounded p u t.2 l⟩⟩

end Sharp

end Ricci5.Kummer.AxisChart
