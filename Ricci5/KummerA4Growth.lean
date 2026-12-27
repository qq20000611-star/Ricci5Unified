import Ricci5.KummerA4Readings

/-! # Event growth of the physical pair, its derivatives, and its square-root scale -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

variable {d : Data p hz} {e : Errors p (.pair z hz)}

theorem sqrt_n (p : Params) (v : 0 ≤ r) : Real.sqrt (r^p.n) = r^p.m := by
  rw [Params.n,mul_comm,pow_mul,Real.sqrt_sq (pow_nonneg v _)]

theorem sqrt_k (p : Params) (v : 0 ≤ r) : Real.sqrt (r^p.k) = r^((p.m:ℝ)+1/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul v,Params.k,Params.n]
  push_cast; congr 1; ring

structure Growth (p : Params) (W : Phase) (c A m C : ℝ) (u : Point) : Prop where
  cyl : Readings p W (window p c u) p.n (p.ρ c u) (C*A)
  lo : m*A*p.ρ c u ^ p.k ≤ mag W u
  hi : mag W u ≤ 2*(C*A)*p.ρ c u ^ p.n
  first : slotMag W .z u ≤ 2*(C*A)*p.ρ c u ^ (p.n-1)
  second : slotMag W .zz u + slotMag W .t u ≤ 4*(C*A)*p.ρ c u ^ (p.n-2)
  half_lo : Real.sqrt m * Real.sqrt A * p.ρ c u ^ ((p.m:ℝ)+1/2) ≤ halfScale W u
  half_hi : halfScale W u ≤ Real.sqrt (2*C) * Real.sqrt A * p.ρ c u ^ p.m

theorem Bounds.growth (b : Bounds d C) (a : 0 < A) (w : ‖e‖ ≤ d.ε*A)
    (l : (Pattern.pair z hz).atEvent c) (i : u ∈ p.strip)
    (h : u.1 < p.T) (v : p.ρ c u ≤ 2*d.r) :
    Growth p (corrected A e) c A d.m C u := by
  have j : Centre p c u := ⟨i,p.ρ_pos c h,v.trans_lt d.near.small⟩
  have k := (relative_bound a w).trans d.small
  have f : Readings p (corrected A e) (window p c u) p.n (p.ρ c u) (C*A) := by
    apply readings (rect_cyl _ _ _) j.pos (mul_nonneg b.pos.le a.le)
      (fun y => (corrected_regular A e y).forward.deriv)
    intro y
    rw [correct_scale a,Pi.smul_apply,mul_comm C]
    simpa only [window,abs_of_pos a] using (b.both _ k y c l j).smul A
  have low : d.m*A*p.ρ c u ^ p.k ≤ mag (corrected A e) u := by
    rw [mag_correct a,mul_comm d.m,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((d.near.both c l).lower _ k u i h v) a.le
  obtain ⟨hi,g,y⟩ := f.nat j.self
  refine ⟨f,low,hi,g,y,?_,?_⟩
  · simpa only [halfScale,Real.sqrt_mul (mul_nonneg d.near.gap.le a.le),
      Real.sqrt_mul d.near.gap.le,sqrt_k p j.pos.le] using Real.sqrt_le_sqrt low
  rw [←mul_assoc] at hi
  have q : 0 ≤ 2*C := by have := b.pos; positivity
  simpa only [halfScale,Real.sqrt_mul (mul_nonneg q a.le),Real.sqrt_mul q,
    sqrt_n p j.pos.le] using Real.sqrt_le_sqrt hi

theorem Bounds.here (b : Bounds d C) (h : d.Ready t) (w : ‖e‖ ≤ d.ε) (x : ℝ) :
    Readings p (corePair e) (cyl p (t,x) (p.κ*σ p z (t,x))) p.n (σ p z (t,x)) C :=
  readings (rect_cyl _ _ _) (σ_pos _ h.time) b.pos.le (core_deriv _) (b.full _ h _ (w.trans d.small) x)

end Mirror

end Ricci5.Kummer.Terminal
