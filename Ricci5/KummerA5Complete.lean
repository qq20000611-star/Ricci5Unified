import Ricci5.KummerA5Space

/-! # Completeness by uniform limits and closed pointwise estimates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Space
variable {ι : Type} {S : Spec ι} {u : ℕ → Space S} {v : Fields ι}

theorem dist_bound (v w : Space S) (i : ι) (x : Point) :
    dist (v.raw i x) (w.raw i x) ≤ dist v w := by
  rw [Real.dist_eq,dist_eq_norm]; exact (v-w).bound i x

def eval (S : Spec ι) (i : ι) (x : Point) : Space S →L[ℝ] ℝ :=
  LinearMap.mkContinuous (LinearMap.mk (AddHom.mk (fun v : Space S => v.raw i x)
    (fun _ _ => rfl)) (fun _ _ => rfl)) 1 (fun v => by
      rw [one_mul,Real.norm_eq_abs]; exact v.bound i x)

theorem point_limit (h : CauchySeq u) :
    ∃ v, Converges (fun n => (u n).raw) v := by
  have c (i : ι) (x : Point) : CauchySeq (fun n => (u n).raw i x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε d
    obtain ⟨N,a⟩ := Metric.cauchySeq_iff.mp h ε d
    exact ⟨N,fun k t l s => (dist_bound _ _ _ _).trans_lt (a k t l s)⟩
  choose f a using fun i x => cauchySeq_tendsto_of_complete (c i x)
  exact ⟨f,a⟩

theorem tail (h : CauchySeq u) (a : Converges (fun n => (u n).raw) v)
    {ε : ℝ} (d : 0 < ε) : ∀ᶠ n in atTop,
      S.outer.test (v - (u n).raw) ε ∧ S.inner.test (v - (u n).raw) ε := by
  obtain ⟨N,m⟩ := Metric.cauchySeq_iff.mp h ε d
  filter_upwards [eventually_ge_atTop N] with n l
  have e : Converges (fun t => (u t-u n).raw) (v-(u n).raw) :=
    fun i x => (a i x).sub_const _
  have g : ∀ᶠ t in atTop, ‖u t - u n‖ ≤ ε := by
    filter_upwards [eventually_ge_atTop N] with t k
    rw [←dist_eq_norm]; exact (m _ k _ l).le
  exact ⟨S.outer.closed e tendsto_const_nhds
    (g.mono fun t q => S.outer.mono (u t-u n).out q),
    S.inner.closed e tendsto_const_nhds (g.mono fun t q => S.inner.mono (u t-u n).inn q)⟩

theorem uniform_limit (h : CauchySeq u) (a : Converges (fun n => (u n).raw) v) :
    Uniform (fun n => (u n).raw) v := by
  intro ε d
  obtain ⟨N,m⟩ := Metric.cauchySeq_iff.mp h ε d
  filter_upwards [eventually_ge_atTop N] with n l i x
  apply le_of_tendsto ((tendsto_const_nhds (x:=(u n).raw i x)).sub (a i x)).abs
  filter_upwards [eventually_ge_atTop N] with k s
  rw [←Real.dist_eq]
  exact (dist_bound _ _ _ _).trans (m _ l _ s).le

instance : CompleteSpace (Space S) := Metric.complete_of_cauchySeq_tendsto fun u h => by
  obtain ⟨v,a⟩ := point_limit h
  have w := S.stable (fun i => (u i).laws) a (uniform_limit h a)
  obtain ⟨n,t,r⟩ := (tail h a zero_lt_one).exists
  have j := S.outer.add t (u n).out
  have k := S.inner.add r (u n).inn
  rw [sub_add_cancel] at j k
  let y := ofBounds (S:=S) w (by positivity) j (by positivity) k
  refine ⟨y,Metric.tendsto_atTop.mpr fun ε d => ?_⟩
  have s := show 0 < ε/3 by positivity
  obtain ⟨K,l⟩ := eventually_atTop.1 (tail h a s)
  refine ⟨K,fun i e => ?_⟩
  rw [dist_comm,dist_eq_norm]
  exact ((y-u i).norm_le s.le (l i e).1 s.le (l i e).2).trans_lt (by linarith)

end Space

end Ricci5.Kummer.Terminal
