import Ricci5.KummerA4SlowScale

/-! # A fixed aperture with room for closed backward cylinders on the whole late strip -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

structure Aperture (d : Data p hz) (C r : ℝ) : Prop where
  pos : 0 < r
  tiny : 20*r ≤ 1
  fit : 6*r ≤ p.κ
  span : 18*r ≤ (p.T-p.t₀)/2
  variation : 16*C*r ≤ d.floor

variable {d : Data p hz}

theorem aperture (d : Data p hz) (h : 0 < C) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → Aperture d C r := by
  have a := p.aperture.1
  have b := d.floor_pos
  have k := sub_pos.mpr p.span
  refine ⟨min (1/20) (min (p.κ/6) (min ((p.T-p.t₀)/36) (d.floor/(16*C)))),
    by positivity,?_⟩
  intro r i v
  simp only [le_min_iff,le_div_iff₀ (show 0 < 16*C by positivity)] at v
  obtain ⟨l,j,y,g⟩ := v
  exact ⟨i,by linarith,by linarith,by linarith,by linarith⟩

structure Safe (d : Data p hz) (t : ℝ) : Prop extends d.Ready t where
  late : (p.T-p.t₀)/2 ≤ t-p.t₀

theorem Data.safe (d : Data p hz) : ∀ᶠ t in 𝓝[<] p.T, Safe d t := by
  filter_upwards [d.ready,Ioo_mem_nhdsLT (show (p.T+p.t₀)/2 < p.T by linarith [p.span])]
    with t h j using ⟨h,by linarith [j.1]⟩

theorem Aperture.fit_gauge (a : Aperture d C r) (h : d.Ready t) (x : ℝ) :
    2*scale p z r (t,x) ≤ p.κ*σ p z (t,x) := by
  have g : (t,x) ∈ p.strip := h.mem
  have i := σ_bound z g h.small
  have j := σ_nn p z (t,x)
  rw [scale_eq z r g,show 2*(r*σ p z (t,x)^2) = (2*r*σ p z (t,x))*σ p z (t,x) by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith [a.pos,a.fit]) j

theorem Aperture.width (a : Aperture d C r) (h : d.Ready t) (x : ℝ) :
    2*scale p z r (t,x) ≤ 18*r := by
  have g : (t,x) ∈ p.strip := h.mem
  have i := pow_le_pow_left₀ (σ_nn _ _ _) (σ_bound z g h.small) 2
  rw [scale_eq z r g]
  nlinarith [mul_le_mul_of_nonneg_left i a.pos.le]

theorem Aperture.unit (a : Aperture d C r) (h : d.Ready t) (x : ℝ) :
    2*scale p z r (t,x) ≤ 1 := (a.width h x).trans (by linarith [a.tiny,a.pos])

theorem Aperture.in_strip (a : Aperture d C r) (h : Safe d t) (x : ℝ)
    (f : Close (t,x) v (2*scale p z r (t,x))) (b : v.1 ≤ t) : v ∈ p.strip := by
  have i := a.width h.toReady x
  have j := a.unit h.toReady x
  have k := f.nn
  have g : |v.1-t| ≤ (2*scale p z r (t,x))^2 := f.time
  exact ⟨by nlinarith [a.span,h.late,(abs_le.mp g).1],b.trans h.time.le⟩

end Mirror

end Ricci5.Kummer.Terminal
