import Ricci5.KummerA4Diffeo

/-! # Chain rule along a moving point with only the partial derivatives of a classical solution -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

variable {U : Jet}

theorem spatial_remainder (a : Classical p U) (v : ContinuousOn (U .z) p.strip) (i : t ∈ p.I)
    (l : ContinuousWithinAt b p.I t) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ s in 𝓝[p.I] t,
      |U .v (s,b s) - U .v (s,b t) - U .z (t,b t)*(b s-b t)| ≤ ε*|b s-b t| := by
  obtain ⟨δ,k,f⟩ := Metric.continuousWithinAt_iff.mp (v (t,b t) i) _ e
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t k),
    l.tendsto.eventually (Metric.ball_mem_nhds (b t) k)] with s j m w
  apply affine_error (a.space s j)
  intro x y
  have g : dist x (b t) < δ := by
    rw [Real.dist_eq,abs_lt] at w
    rw [Real.dist_eq,abs_lt]
    rcases mem_uIcc.mp y with h|h <;> constructor <;> linarith [w.1,w.2,h.1,h.2]
  have h := f (x:=(s,x)) j (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp m) g)
  exact (Real.dist_eq _ _).symm.trans_le h.le

theorem along_curve (a : Classical p U) (v : ContinuousOn (U .z) p.strip) (i : t ∈ p.I)
    (l : HasDerivWithinAt b h p.I t) :
    HasDerivWithinAt (fun s => U .v (s,b s)) (U .t (t,b t) + U .z (t,b t)*h) p.I t := by
  let F := fun s => U .v (s,b s)
  let H := fun s => U .v (s,b t) + U .z (t,b t)*b s
  have j : HasDerivWithinAt H (U .t (t,b t) + U .z (t,b t)*h) p.I t :=
    (a.time _ _ i).add (l.const_mul _)
  rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε k
  let m := |h|+1
  have d : 0 < m := by unfold m; positivity
  have e : 0 < ε/2/m := by positivity
  have b₁ := Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp l) _ zero_lt_one
  have b₂ := Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp j) _ (half_pos k)
  have g := spatial_remainder a v i l.continuousWithinAt e
  filter_upwards [b₁,b₂,g.filter_mono
    (nhdsWithin_mono _ (sdiff_subset (t:={t})))] with s q r w
  rw [Real.dist_eq] at q r ⊢
  have z : |slope b t s| ≤ m := by
    unfold m; linarith only [q,abs_sub_abs_le_abs_sub (slope b t s) h]
  rw [slope_def_field,abs_div] at z
  have o : |slope F t s-slope H t s| ≤ ε/2 := by
    rw [slope_def_field,slope_def_field,←sub_div,abs_div]
    have p₁ : F s-F t-(H s-H t) = U .v (s,b s) - U .v (s,b t) - U .z (t,b t)*(b s-b t) := by
      unfold F H; ring
    rw [p₁]
    calc
      _ ≤ ε/2/m * |b s-b t| / |s-t| := div_le_div_of_nonneg_right w (abs_nonneg _)
      _ ≤ ε/2/m*m := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left z e.le
      _ = _ := div_mul_cancel₀ _ d.ne'
  exact (abs_sub_le _ (slope H t s) _).trans_lt ((add_lt_add_of_le_of_lt o r).trans_eq
    (add_halves ε))

end Anchor

end Ricci5.Kummer.Terminal
