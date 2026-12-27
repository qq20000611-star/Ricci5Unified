import Ricci5.KummerMainBall

/-! # Recovering one-sided and interior derivatives of pointwise limits -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion


namespace Limits
variable {ι : Type*} {L : Filter ι} [L.NeBot]

/-- The mean value inequality on the intersection with a ball lets the
derivative be recovered at a closed time face, including for nets. -/
theorem derivative {f g : ι → ℝ → ℝ} {F : ℝ → ℝ} {G x : ℝ} {D : Set ℝ}
    (conv : Convex ℝ D) (hx : x ∈ D)
    (ft : ∀ y ∈ D, Tendsto (fun n => f n y) L (𝓝 (F y)))
    (gt : Tendsto (fun n => g n x) L (𝓝 G))
    (d : ∀ᶠ n in L, ∀ y ∈ D, HasDerivWithinAt (f n) (g n y) D y)
    (eq : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n in L, ∀ y ∈ D, dist y x < r → |g n y - g n x| ≤ ε) :
    HasDerivWithinAt F G D x := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε e
  obtain ⟨r,rp,k⟩ := eq ε e
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x rp)]
    with y hy hr
  have z := ((ft y hy).sub (ft x hx)).sub (gt.const_mul (y-x))
  simp only [smul_eq_mul]
  apply le_of_tendsto z.norm
  filter_upwards [d,k] with n hn bn
  let B := D ∩ Metric.ball x r
  let p := fun t => f n t - t * g n x
  have deriv (t) (h : t ∈ B) : HasDerivWithinAt p (g n t - g n x) B t := by
    have m := ((hasDerivAt_id' t).mul_const (g n x)).hasDerivWithinAt (s:=B)
    rw [one_mul] at m
    exact ((hn t h.1).mono inter_subset_left).sub m
  have b (t) (h : t ∈ B) : ‖g n t - g n x‖ ≤ ε := bn t h.1 h.2
  have w := (conv.inter (convex_ball x r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    deriv b (show x ∈ B from ⟨hx,Metric.mem_ball_self rp⟩) (show y ∈ B from ⟨hy,hr⟩)
  rwa [show f n y - f n x - (y-x)*g n x = p y-p x by unfold p; ring]

omit [L.NeBot] in
theorem oscillation {p : Params} {q : ℝ → Point} {x M : ℝ} {D : Set ℝ}
    {g : ι → Fn} (hx : x ∈ D) (hq : ContinuousAt q x) (b : MapsTo q D p.strip)
    (a : ∀ᶠ n in L, Osc p.strip (g n) p.α M) (ε : ℝ) (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in L, ∀ y ∈ D, dist y x < r → |g n (q y) - g n (q x)| ≤ ε := by
  have t : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have v := (t.rpow_const (Or.inr p.holder.pos.le)).const_mul M
  rw [Real.zero_rpow p.holder.pos.ne',mul_zero] at v
  obtain ⟨h,hp,hk⟩ := (eventually_mem_nhdsWithin.and (v.eventually (ge_mem_nhds e))).exists
  have c : ContinuousAt (fun y => distP (q x) (q y)) x := by
    unfold distP
    exact (hq.snd.sub continuousAt_const).abs.add (hq.fst.sub continuousAt_const).abs.sqrt
  have w : distP (q x) (q x) < h := by simpa [distP] using (show 0 < h from hp)
  obtain ⟨r,rp,k⟩ := Metric.mem_nhds_iff.mp (c.eventually (gt_mem_nhds w))
  refine ⟨r,rp,a.mono fun n hn y hy d => ?_⟩
  exact (hn (b hx) (b hy) hp (le_of_lt (k (show y ∈ Metric.ball x r from d)))).trans hk

end Limits

end Ricci5.Kummer.Main
