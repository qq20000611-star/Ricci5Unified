import Ricci5.KummerA5Simple

/-! # Uniform stability near each simple limiting root over a bounded set of corrections -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x y r d D M : ℝ}

def slopeAt (p : Params) (b : Pattern) (c x : ℝ) := model p b c 0 1 1 x
def heightAt (p : Params) (b : Pattern) (c x : ℝ) := model p b c 1 0 1 x

def chartFn (e : Errors p b) (c r : ℝ) := view e c 0 0 r 1

theorem compact_approach (p : Params) (e : b.atEvent c) (i : Fin 2) (j : ℕ) (l : j ≤ 1)
    (x M : ℝ) {ε : ℝ} (d : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ r in 𝓝[>] 0, ∀ u : Errors p b, ‖u‖ ≤ M →
      ∀ y ∈ segment x δ, |view u c i j r 1 y - model p b c i j 1 x| < ε := by
  have v := half_pos d
  have t := (model_diff p b c i j 1 x).continuousAt
  obtain ⟨a,g,k⟩ := Metric.continuousAt_iff.mp t _ v
  have h : 1 ≤ |x|+1 := by linarith [abs_nonneg x]
  refine ⟨min (a/2) 1,by positivity,min_le_right _ _,?_⟩
  filter_upwards [uniform_view p e h i l M v] with r w u m y z
  obtain ⟨f,o⟩ := le_min_iff.mp (in_segment.mp z)
  have b' : |y| ≤ |x|+1 := by
    have l₁ := abs_sub_le y x 0
    rw [sub_zero,sub_zero] at l₁
    linarith
  have y₁ := k (x:=y) (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at y₁
  have y₂ := w u m 1 (by simp) y b'
  exact (abs_sub_le _ (model p b c i j 1 y) _).trans_lt (by linarith)

theorem late_diff (p : Params) (b : Pattern) (c : ℝ) :
    ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ∀ i y,
      HasDerivAt (view e c i 0 r 1) (view e c i 1 r 1 y) y := by
  filter_upwards [small_scale p (le_refl (1:ℝ))] with r h e i y
  exact view_diff e c i h.1 (by rw [mul_one]; exact ⟨by linarith [h.2.2.1],
    sub_le_self _ (sq_nonneg _)⟩) y

theorem stable_view (e : b.atEvent c) (z : x ∈ rootsH p.a p.n) (M : ℝ) :
    ∃ δ m : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < m ∧
      ∀ d, 0 < d → d ≤ δ → ∀ᶠ r in 𝓝[>] 0, ∀ u : Errors p b, ‖u‖ ≤ M →
        RootWindow (chartFn u c r) x d m ∧
          (∀ y ∈ segment x d, m ≤ |view u c 0 1 r 1 y| ∧ m ≤ |view u c 1 0 r 1 y|) := by
  obtain ⟨v,h,k⟩ := model_root e z
  let m := min |slopeAt p b c x| |heightAt p b c x| / 4
  have n : 0 < m := div_pos (lt_min (abs_pos.mpr h) (abs_pos.mpr k)) (by norm_num)
  have i : 3*m ≤ |model p b c 0 1 1 x| := by
    change 3*m ≤ |slopeAt p b c x|
    linarith [show 4*m ≤ |slopeAt p b c x| by unfold m; linarith [min_le_left |slopeAt p b c x| |heightAt p b c x|]]
  have j : 3*m ≤ |model p b c 1 0 1 x| := by
    change 3*m ≤ |heightAt p b c x|
    linarith [show 4*m ≤ |heightAt p b c x| by unfold m; linarith [min_le_right |slopeAt p b c x| |heightAt p b c x|]]
  obtain ⟨a,l,o,g⟩ := compact_approach p e 0 1 le_rfl x M n
  obtain ⟨a',l',_,g'⟩ := compact_approach p e 1 0 (by decide) x M n
  refine ⟨min a a',m,lt_min l l',(min_le_left _ _).trans o,n,?_⟩
  intro d s t
  obtain ⟨y,y₁,_,b₁⟩ := compact_approach p e 0 0 (by decide) x M (mul_pos n s)
  filter_upwards [g,g',b₁,late_diff p b c] with r w w' k₁ f u b₂
  have h₁ := k₁ u b₂ x (self_segment x y₁.le)
  rw [v,sub_zero] at h₁
  have b₃ (y) (j : y ∈ segment x d) :=
    w u b₂ y (in_segment.mpr ((in_segment.mp j).trans (t.trans (min_le_left _ _))))
  refine ⟨stable_root s n i (f u 0) (fun _ a => (b₃ _ a).le) h₁,?_⟩
  intro y m₁
  have p₁ := b₃ y m₁
  have p₂ := w' u b₂ y (in_segment.mpr ((in_segment.mp m₁).trans (t.trans (min_le_right _ _))))
  constructor
  · linarith [abs_sub_abs_le_abs_sub (model p b c 0 1 1 x) (view u c 0 1 r 1 y),
      abs_sub_comm (model p b c 0 1 1 x) (view u c 0 1 r 1 y)]
  linarith [abs_sub_abs_le_abs_sub (model p b c 1 0 1 x) (view u c 1 0 r 1 y),
    abs_sub_comm (model p b c 1 0 1 x) (view u c 1 0 r 1 y)]

end Ricci5.Kummer.Terminal
