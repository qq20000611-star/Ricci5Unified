import Ricci5.KummerA5Displacement

/-! # The second rescaling at the corrected zero, on the width r² -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x d r s D M : ℝ}

def probe (e : Errors p b) (c x r s : ℝ) : Point :=
  (p.T-r^2,crossing e c x r + r^2*s)

def magnify (e : Errors p b) (c x r s : ℝ) (i : Fin 2) :=
  corePair e i .v (probe e c x r s) / r^p.k

def signedPair (p : Params) (b : Pattern) (c x s : ℝ) (i : Fin 2) :=
  if i = 0 then slopeAt p b c x * s else heightAt p b c x

theorem probe_eq (e : Errors p b) (c x r s : ℝ) :
    probe e c x r s = zoom p c r 1 (track e c x r+r*s) := by
  unfold probe crossing zoom; ext <;> simp
  ring

theorem magnify_0 (e : Errors p b) (c x r s : ℝ) :
    magnify e c x r s 0 = chartFn e c r (track e c x r+r*s) / r := by
  rw [magnify,probe_eq,chartFn,view_value,Params.d_zero,Params.k,pow_succ,div_div]

theorem magnify_1 (e : Errors p b) (c x r s : ℝ) :
    magnify e c x r s 1 = view e c 1 0 r 1 (track e c x r+r*s) := by
  rw [magnify,probe_eq,view_value,Params.d_one]

theorem track_segment (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (M D : ℝ) (l : 0 < d) :
    ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M → ∀ s : ℝ, |s| ≤ D →
      uIcc (track e c x r) (track e c x r+r*s) ⊆ segment x d := by
  have h := half_pos l
  have g : Tendsto (fun r : ℝ => r*D) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((tendsto_id.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const D)
  filter_upwards [track_close a z M h,g.eventually (gt_mem_nhds h),self_mem_nhdsWithin]
    with r t i v e m y k
  have y₁ := (t e m).1
  have r₁ : 0 < r := v
  refine uIcc_subset_Icc (in_segment.mpr (by linarith)) (in_segment.mpr ?_)
  rw [add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos r₁]
  linarith [mul_le_mul_of_nonneg_left k r₁.le]

theorem magnify_estimate {e : Errors p b} (h : 0 < r) (u : chartFn e c r (track e c x r) = 0)
    (a : ∀ y, HasDerivAt (view e c 0 0 r 1) (view e c 0 1 r 1 y) y)
    {ε : ℝ} (k : ∀ y ∈ uIcc (track e c x r) (track e c x r+r*s),
      |view e c 0 1 r 1 y - slopeAt p b c x| ≤ ε) :
    |magnify e c x r s 0 - slopeAt p b c x * s| ≤ ε * |s| := by
  have q := affine_error a k
  unfold chartFn at u
  rw [u,sub_zero,add_sub_cancel_left,abs_mul,abs_of_pos h] at q
  rw [magnify_0,chartFn,div_sub' h.ne',abs_div,abs_of_pos h,div_le_iff₀ h]
  convert! q using 1 <;> ring_nf

end Ricci5.Kummer.Terminal
