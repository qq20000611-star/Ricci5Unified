import Ricci5.KummerJetTranslation
import Ricci5.KummerJetProduct
import Ricci5.KummerJetBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Commuting local smoothing with finitely many linear rows.
Only the admissible smoothing radius uses the size of the original
jet. The output bound uses the forcing and an arbitrary positive error. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

open MeasureTheory
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {o : E} {R s α M J : ℝ} {g : E → Z} {A : I → E → Z →L[ℝ] ℝ}

theorem jet_commutator (hs : 0 < s) (hR : s < R) (hr : R ≤ 1)
    (ha : 0 < α) (hb : α < 1) (hm : 0 < M)
    (g0 : ∀ x ∈ closedBall o R, ‖g x‖ ≤ M)
    (g1 : ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
      ‖g x - g y‖ ≤ M * dist x y ^ α)
    (sm : ∀ j, ∀ x ∈ closedBall o R, ContDiffAt ℝ 1 (A j) x)
    (H : ∀ j, Box (closedBall o R) R α (fun x => A j x (g x)) J)
    (e : ℝ) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ (μ : Measure E) {k : E → ℝ}, Integrable k μ →
      (∫ t, k t ∂μ) = 1 → (∀ t, 0 ≤ k t) → Function.support k ⊆ ball 0 d →
      (∀ x ∈ closedBall o s, Integrable (fun t => k t • g (x-t)) μ) →
      ∀ j, Box (closedBall o s) s α (fun x => A j x (∫ t, k t • g (x-t) ∂μ)) (J + e) := by
  let ε := e/(2*M)
  have he' : 0 < ε := by unfold ε; positivity
  choose σ hp ht using fun j => jet_translation ha hb hs hR (sm j) ε he'
  let d := min (R-s) (Finset.univ.inf' Finset.univ_nonempty σ)
  have hd : 0 < d := lt_min (sub_pos.mpr hR)
    ((Finset.lt_inf'_iff _).mpr (fun j _ => hp j))
  refine ⟨d,hd,?_⟩
  intro μ k hk mass pos supp int j
  refine jet_box_average hs (add_nonneg (H 0).nonneg he.le) hk mass pos int ?_
  intro t h
  have small := mem_ball.mp (supp h)
  have inc (x : E) (hx : x ∈ closedBall o s) : x - t ∈ closedBall o R := by
    have ht' : dist (x-t) x < R-s := by simpa using small.trans_le (min_le_left _ _)
    exact mem_closedBall.mpr ((dist_triangle (x-t) x o).trans (by linarith [mem_closedBall.mp hx]))
  have fit : t ∈ ball (0:E) (σ j) :=
    mem_ball.mpr (small.trans_le ((min_le_right _ _).trans (Finset.inf'_le σ (Finset.mem_univ j))))
  obtain ⟨a,b⟩ := ht j _ fit
  have eq : 2 * ε * M = e := by unfold ε; field_simp
  rw [← eq]
  exact jet_shift_bound hs hR.le hr ha hm.le he'.le g0 g1 (H j) inc a b

end Ricci5.Kummer.Schauder.SecondOrder
