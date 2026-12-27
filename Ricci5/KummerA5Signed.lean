import Ricci5.KummerA5CrossScale

/-! # The signed pair limit uniformly on bounded s sets, uniformly in the correction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x : ℝ}

theorem signed_uniform (a : b.atEvent c) (z : x ∈ rootsH p.a p.n)
    (M D : ℝ) {ε : ℝ} (v : 0 < ε) :
    ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M → ∀ s : ℝ, |s| ≤ D →
      dist (signedPair p b c x s) (magnify e c x r s) < ε := by
  let η := ε/(|D|+1)
  have k : 0 < η := by unfold η; positivity
  obtain ⟨d,i,_,l⟩ := compact_approach p a 0 1 le_rfl x M k
  obtain ⟨d',j,_,l'⟩ := compact_approach p a 1 0 (by decide) x M v
  filter_upwards [l,l',track_segment a z M D i,track_segment a z M D j,
    track_close a z M i,late_diff p b c,self_mem_nhdsWithin] with r h g t y u q w e m s b'
  rw [dist_comm,dist_pi_lt_iff v]
  intro n
  fin_cases n
  · rw [Real.dist_eq]
    have w₁ := magnify_estimate (c:=c) (x:=x) (s:=s) (e:=e)
      (show 0 < r from w) (u e m).2 (q e 0) (ε:=η)
      (fun _ h₁ => (h e m _ (t e m s b' h₁)).le)
    apply w₁.trans_lt
    have e' : η * (|D|+1) = ε := div_mul_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_left
      (b'.trans_lt (lt_of_le_of_lt (le_abs_self _) (by linarith : |D| < |D|+1))) k).trans_eq e'
  rw [Real.dist_eq]
  change |magnify e c x r s 1 - heightAt p b c x| < ε
  rw [magnify_1]; exact g e m _ (y e m s b' right_mem_uIcc)

theorem signed_limit (a : b.atEvent c) (z : x ∈ rootsH p.a p.n)
    (e : Errors p b) (D : ℝ) :
    TendstoUniformlyOn (magnify e c x) (signedPair p b c x) (𝓝[>] 0) (Icc (-D) D) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε v
  filter_upwards [signed_uniform a z ‖e‖ D v] with r w s m
  exact w e le_rfl _ (abs_le.mpr m)

theorem signed_formula (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) :
    slopeAt p b c x = b.lead c p.n * deriv (H p.a p.n) x ∧
    heightAt p b c x = b.lead c p.k * H p.a p.k x ∧
    slopeAt p b c x ≠ 0 ∧ heightAt p b c x ≠ 0 :=
  ⟨model_H' _ _ _ _ _,model_H _ _ _ _ _,(model_root a z).2⟩

end Ricci5.Kummer.Terminal
