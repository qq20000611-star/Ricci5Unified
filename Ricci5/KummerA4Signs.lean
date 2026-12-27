import Ricci5.KummerA4Exterior

/-! # Uniform late signs for arbitrary small corrections, independent of amplitude -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

structure Data (p : Params) (hz : z ∈ Ioo 0 Real.pi) where
  r : ℝ
  m : ℝ
  D : ℝ
  l : ℝ
  ε : ℝ
  near : Neighborhoods p hz r m D
  far : 0 < l
  pos : 0 < ε
  small : ε ≤ 1
  sep : ∀ x ∈ away z r, l ≤ |q z x|
  positive : ∀ᶠ t in 𝓝[<] p.T, ∀ e : Errors p (.pair z hz), ‖e‖ ≤ ε →
    ∀ x ∈ away z r, ε ≤ corePair e 0 .v (t,x)

theorem data (p : Params) (hz : z ∈ Ioo 0 Real.pi) : Nonempty (Data p hz) := by
  obtain ⟨r,m,D,a⟩ := neighborhoods p hz
  obtain ⟨l,ε,i,v,h,s,k⟩ := exterior p hz a.rad
  exact ⟨r,m,D,l,ε,a,i,v,h,s,k⟩

structure Data.Ready (d : Data p hz) (t : ℝ) : Prop extends Late p d.r t where
  outer : ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε →
    ∀ x ∈ away z d.r, d.ε ≤ corePair e 0 .v (t,x)

theorem Data.ready (d : Data p hz) : ∀ᶠ t in 𝓝[<] p.T, d.Ready t := by
  filter_upwards [late p d.near.rad,d.positive] with t i k using ⟨i,k⟩

variable {d : Data p hz} {e : Errors p (.pair z hz)}

theorem Data.Ready.annulus (h : d.Ready t) (a : 0 < A) (w : ‖e‖ ≤ d.ε*A)
    (b : (Pattern.pair z hz).atEvent c) (k : |x-c| ≤ d.r)
    (j : d.D*par p t ≤ |x-c|) :
    d.m*A*p.ρ c (t,x)^p.n ≤ corrected A e 0 .v (t,x) := by
  have g := (d.near.both c b).annulus _ ((relative_bound a w).trans d.small) (t,x)
    h.mem h.time (h.fit k) j
  rw [correct_scale a,mul_comm d.m,mul_assoc]; exact mul_le_mul_of_nonneg_left g a.le

theorem Data.Ready.exterior (h : d.Ready t) (a : 0 < A) (w : ‖e‖ ≤ d.ε*A)
    (k : x ∈ away z d.r) : A*d.ε ≤ corrected A e 0 .v (t,x) := by
  rw [correct_scale a]; exact mul_le_mul_of_nonneg_left (h.outer _ (relative_bound a w) _ k) a.le

theorem Data.Ready.positive (h : d.Ready t) (a : 0 < A) (w : ‖e‖ ≤ d.ε*A)
    (y : x ∈ arc) (j : ∀ c, (Pattern.pair z hz).atEvent c → d.D*par p t ≤ |x-c|) :
    0 < corrected A e 0 .v (t,x) := by
  rcases dichotomy hz d.r y with ⟨c,b,i⟩|l
  · exact (mul_pos (mul_pos d.near.gap a) (pow_pos (p.ρ_pos c (u:=(t,x)) h.time) _)).trans_le
      (h.annulus a w b i (j c b))
  exact (mul_pos a d.pos).trans_le (h.exterior a w l)

theorem Data.Ready.centre (h : d.Ready t) (y : |x-c| ≤ d.r) : Centre p c (t,x) :=
  ⟨h.mem,p.ρ_pos c h.time,(h.fit y).trans_lt d.near.small⟩

end Mirror

end Ricci5.Kummer.Terminal
