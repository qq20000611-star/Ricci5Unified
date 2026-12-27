import Ricci5.KummerPoleRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Choose the sign patch before varying any parameters. All orders are controlled on a single relative ball. The constants are independent of the centre and its direction. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

open Metric
namespace PoleFrame

def safe (c C d : ℝ) (s : Bool) :=
  annulus (c/2) (2*C) ∩ ⋂ v ∈ (domain s)ᶜ, {p : Period | d ≤ dist v p}

theorem safe_compact (c C d : ℝ) (s : Bool) : IsCompact (safe c C d s) :=
  (compact_annulus _ _).inter_right (isClosed_iInter fun _v => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.dist continuous_id))

theorem safe_hit {c C d : ℝ} (hd : 0 < d) {s : Bool} {p : Period}
    (hp : p ∈ safe c C d s) : p ∈ domain s := by
  by_contra h
  have e : d ≤ dist p p := mem_iInter₂.mp hp.2 p h
  exact hd.not_ge (by simpa using e)

theorem spin_bound (c C : ℝ) {d : ℝ} (hd : 0 < d) (s : Bool) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ safe c C d s, ‖iteratedFDeriv ℝ n (spin s) p‖ ≤ B := by
  have ct : ContinuousOn (fun p => ‖iteratedFDeriv ℝ n (spin s) p‖) (safe c C d s) := by
    intro q hq
    have hlt : (n:WithTop ℕ∞)<(↑(⊤:ℕ∞) : WithTop ℕ∞) := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
    exact ((spin_smooth (safe_hit hd hq)).differentiableAt_iteratedFDeriv hlt).continuousAt.norm.continuousWithinAt
  obtain ⟨B,b⟩ := (safe_compact c C d s).bddAbove_image ct
  exact ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),
    fun p hp => (b (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩

theorem uniform_spin {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ (d : ℝ) (B : ℕ → ℝ), 0 < d ∧ (∀ n, 0 < B n) ∧
      ∀ p ∈ annulus c C, ∃ s : Bool, ∀ q ∈ ball p d,
        q ∈ domain s ∧ magnitude q ∈ Ioo (c/2) (2*C) ∧
        ∀ n, ‖iteratedFDeriv ℝ n (spin s) q‖ ≤ B n := by
  obtain ⟨r,hr,inc⟩ := uniform_domain hc hC
  choose B pos est using spin_bound c C (half_pos hr)
  refine ⟨r/2,fun n => max (B false n) (B true n),half_pos hr,
    fun n => (pos false n).trans_le (le_max_left _ _),?_⟩
  intro p hp
  obtain ⟨s,h⟩ := inc p hp
  refine ⟨s,?_⟩
  intro q hq
  obtain ⟨hit,mag⟩ := h q (ball_subset_ball (half_lt_self hr).le hq)
  have mem : q ∈ safe c C (r/2) s := by
    refine ⟨⟨mag.1.le,mag.2.le⟩,mem_iInter₂.mpr ?_⟩
    intro v hv
    change r / 2 ≤ dist v q
    by_contra! less
    exact hv (h v (mem_ball.mpr ((dist_triangle v q p).trans_lt
      (by linarith [mem_ball.mp hq])))).1
  exact ⟨hit,mag,fun n => (est s n q mem).trans (by cases s; exact le_max_left _ _; exact le_max_right _ _)⟩

end PoleFrame

end Ricci5.Kummer.Forms
