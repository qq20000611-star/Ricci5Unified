import Ricci5.KummerWindowRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The flat dual norm dominates every real component. The common
window radius comparison converts the pointwise weight to the test scale. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric Schauder GaugeWeight

theorem uniform_window_components {ν : ℝ} (lo : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : BackgroundScale} {u : OneForm} {B h : ℝ} {t : Torus},
      0 ≤ B → atWeight (geometry P) (ν+2) u B → 0 < h → h ≤ 1 →
      Admissible P h (.window t) → ∀ (j : I) (x : E), x ∈ closedBall (0:E) h →
        h^(ν+2) * |windowReal t u j x| ≤ C*B := by
  obtain ⟨D,hD,rad⟩ := uniform_window_radius
  refine ⟨D^(ν+2),Real.rpow_pos_of_pos hD _,?_⟩
  intro P u B h t _ hu hh _ ad j x hx
  obtain ⟨q,eq,ext⟩ := ad x hx
  let y := windowParam t q
  have len : |windowReal t u j x| ≤ Physical.length P.energy u y := by
    have frame := dual_in_frame P ((ChartIndex.window t).atParam q) ext (u y)
    have val : sumSquares (windowReal t u) x = dualSquare P y (u y) := by
      rw [windowReal_square,← eq,representative_at u (.window t) q]
      exact frame.symm
    rw [Physical.length,legendre,← val]
    apply (Real.le_sqrt (abs_nonneg _) (sumSquares_nonneg _ _)).mpr
    rw [sq_abs]
    exact Finset.single_le_sum (f:=fun k => (windowReal t u k x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have weight := hu y
  change (fourth P.a y)^((ν+2)/4) * Physical.length P.energy u y ≤ B at weight
  rw [← radius_pow P.ha] at weight
  have rpos := P.ha.trans_le (radius_lower P.ha y)
  have scale : h^(ν+2) ≤ (D*radiusAt P.a y)^(ν+2) :=
    Real.rpow_le_rpow hh.le (rad hh ad x hx q eq) (by positivity)
  rw [Real.mul_rpow hD.le rpos.le] at scale
  exact (mul_le_mul scale len (abs_nonneg _) (by positivity)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left weight (by positivity)))

end Ricci5.Kummer.RealGeometry
