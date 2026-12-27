import Ricci5.KummerChartTailCompactness
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # First order Taylor bounds on an expanding sequence of boxes -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : ℕ → ℕ}

/-- The index threshold may depend even on the second point. In particular a
    chart need not extend to a prescribed neighborhood at any early index. -/
def Remainder (f : ℕ → F → E) (D : ℕ → F →L[ℝ] E) (s : Set F) (x : F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[s] x, ∀ᶠ n in atTop,
    ‖f n y - f n x - D n (y - x)‖ ≤ ε * ‖y - x‖

theorem remainder_of_box {f : ℕ → F → E} {D : ℕ → F → F →L[ℝ] E} {s : Set F} {x : F}
    (hs : Convex ℝ s) (hx : x ∈ s)
    (h : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ᶠ n in atTop,
      ∀ y ∈ Metric.ball x r ∩ s,
      HasFDerivWithinAt (f n) (D n y) s y ∧ ‖D n y - D n x‖ ≤ ε) :
    Remainder f (fun n => D n x) s x := by
  intro ε he
  obtain ⟨r,hr,H⟩ := h ε he
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr)] with y hy
  filter_upwards [H] with n hn
  exact ((convex_ball x r).inter hs).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun v hv => (hn v hv).1.mono inter_subset_right)
    (fun v hv => (hn v hv).2) ⟨Metric.mem_ball_self hr,hx⟩ ⟨hy.2,hy.1⟩

theorem Remainder.limit {f : ℕ → F → E} {D : ℕ → F →L[ℝ] E} {s : Set F} {x : F}
    (h : Remainder f D s x) (hm : StrictMono φ) (hx : x ∈ s)
    {g : F → E} {d : F →L[ℝ] E}
    (hg : ∀ y ∈ s, Tendsto (fun n => f (φ n) y) atTop (𝓝 (g y)))
    (hd : ∀ y, Tendsto (fun n => D (φ n) y) atTop (𝓝 (d y))) :
    HasFDerivWithinAt g d s x := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [h ε he,self_mem_nhdsWithin] with y hy my
  exact le_of_tendsto (((hg y my).sub (hg x hx)).sub (hd (y-x))).norm
    (hm.tendsto_atTop.eventually hy)

theorem Remainder.full {f : ℕ → F → E} {D : ℕ → F →L[ℝ] E} {x : F}
    (h : Remainder f D univ x) (hm : StrictMono φ)
    {g : F → E} {d : F →L[ℝ] E}
    (hg : ∀ y, Tendsto (fun n => f (φ n) y) atTop (𝓝 (g y)))
    (hd : Tendsto (fun n => D (φ n)) atTop (𝓝 d)) :
    HasFDerivAt g d x :=
  (h.limit hm (mem_univ _) (fun y _ => hg y)
    (fun y => (((ContinuousLinearMap.apply ℝ E) y).continuous.tendsto _).comp hd)).hasFDerivAt univ_mem

def LineBound (f : ℕ → ℝ → E) (D : ℕ → E) :=
  Remainder f (fun n => ContinuousLinearMap.toSpanSingleton ℝ (D n))

theorem LineBound.limit {f : ℕ → ℝ → E} {D : ℕ → E} {s : Set ℝ} {x : ℝ}
    (h : LineBound f D s x) (hm : StrictMono φ) (hx : x ∈ s)
    {g : ℝ → E} {d : E}
    (hg : ∀ y ∈ s, Tendsto (fun n => f (φ n) y) atTop (𝓝 (g y)))
    (hd : Tendsto (fun n => D (φ n)) atTop (𝓝 d)) :
    HasDerivWithinAt g d s x :=
  hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
    (Remainder.limit h hm hx hg (fun y => (tendsto_const_nhds (x:=y)).smul hd))

theorem LineBound.full {f : ℕ → ℝ → E} {D : ℕ → E} {x : ℝ}
    (h : LineBound f D univ x) (hm : StrictMono φ)
    {g : ℝ → E} {d : E}
    (hg : ∀ y, Tendsto (fun n => f (φ n) y) atTop (𝓝 (g y)))
    (hd : Tendsto (fun n => D (φ n)) atTop (𝓝 d)) :
    HasDerivAt g d x :=
  (h.limit hm (mem_univ _) (fun y _ => hg y) hd).hasDerivAt univ_mem
end Ricci5.Kummer.MovingCap
