import Ricci5.KummerA6Ramps

/-! # Interior probes determine all values of a continuous path including endpoint traces -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Time
open Sewing
open scoped ContDiff
variable {a b x y l r t ε : ℝ} {f g v : ℝ → ℝ}

def probe (a b l r : ℝ) (f : ℝ → ℝ) := ∫ t in a..b, deriv (rise l r) t * f t

theorem Ramp.ab (h : Ramp a b l r) : Sewing.Sub a b a b :=
  ⟨le_rfl, (h.lo.trans (h.gap.trans h.hi)).le,le_rfl⟩

theorem Ramp.close (h : Ramp a b l r) (c : ContinuousOn f (Icc a b))
    (g : ∀ t ∈ Icc l r, dist (f t) (f x) < ε) :
    dist (probe a b l r f) (f x) ≤ ε := by
  have w := ((smooth l r).continuous_deriv (by simp)).continuousOn (s:=Icc a b)
  let v := fun t => deriv (rise l r) t * f x
  have e : (∫ t in a..b, v t) = f x := by
    unfold v
    rw [intervalIntegral.integral_mul_const,h.mass,one_mul]
  have m : (∫ t in a..b, deriv (rise l r) t * ε) = ε := by
    rw [intervalIntegral.integral_mul_const,h.mass,one_mul]
  rw [Real.dist_eq,probe,←e]
  erw [←intervalIntegral.integral_sub (h.ab.int (w.mul c))
    (h.ab.int (w.mul continuousOn_const))]
  refine (intervalIntegral.abs_integral_le_integral_abs h.ab.order).trans
    (le_trans ?_ m.le)
  apply intervalIntegral.integral_mono_on h.ab.order
    (h.ab.int (((w.mul c).sub (w.mul continuousOn_const)).abs))
    (h.ab.int (w.mul continuousOn_const))
  intro t _
  dsimp only [v,Pi.sub_apply,Pi.mul_apply]
  rw [←mul_sub,abs_mul,abs_of_nonneg (h.weight t)]
  by_cases j : t ∈ Icc l r
  · exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (g t j).le) (h.weight t)
  · simp [h.support j]

theorem Ramp.test {l' r' : ℝ} (h : Ramp a b l r) (k : Ramp a b l' r') :
    tsupport (rise l r - rise l' r') ⊆ Ioo a b := by
  refine (closure_minimal (t:=Icc (min l l') (max r r')) ?_ isClosed_Icc).trans ?_
  · intro t ht
    by_contra u
    apply ht
    rw [Pi.sub_apply]
    rcases (not_and_or.mp u) with p|p
    · obtain ⟨i,j⟩ := lt_min_iff.mp (lt_of_not_ge p)
      rw [h.first i.le,k.first j.le,sub_zero]
    · obtain ⟨i,j⟩ := max_lt_iff.mp (lt_of_not_ge p)
      rw [h.last i.le,k.last j.le,sub_self]
  · exact fun _ i => ⟨lt_of_lt_of_le (lt_min h.lo k.lo) i.1,
      lt_of_le_of_lt i.2 (max_lt h.hi k.hi)⟩

def Killed (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → tsupport v ⊆ Ioo a b →
    (∫ t in a..b, deriv v t * f t) = 0

theorem Killed.probes {l' r' : ℝ} (d : Killed a b f) (c : ContinuousOn f (Icc a b))
    (h : Ramp a b l r) (k : Ramp a b l' r') :
    probe a b l r f = probe a b l' r' f := by
  have m := d _ ((smooth l r).sub (smooth l' r')) (h.test k)
  unfold probe
  apply sub_eq_zero.mp
  erw [←intervalIntegral.integral_sub (h.ab.int
    (((smooth l r).continuous_deriv (by simp)).continuousOn.mul c))
    (k.ab.int (((smooth l' r').continuous_deriv (by simp)).continuousOn.mul c))]
  exact (intervalIntegral.integral_congr fun t _ => by
    dsimp only [Pi.mul_apply]
    erw [deriv_sub ((smooth l r).differentiable (by simp) t)
      ((smooth l' r').differentiable (by simp) t),sub_mul]).trans m

theorem Killed.constant (d : Killed a b f) (c : ContinuousOn f (Icc a b))
    (j : Sewing.Sub a b x y) : f y = f x := by
  rcases j.order.eq_or_lt with p|p
  · rw [p]
  have i := lt_of_le_of_lt j.left (lt_of_lt_of_le p j.right)
  by_contra u
  have r := half_pos (half_pos (dist_pos.mpr u))
  obtain ⟨l,r₀,h,s⟩ := near i j.first c r
  obtain ⟨l',r₁,k,t⟩ := near i j.last c r
  have z := h.close c s
  rw [d.probes c h k] at z
  have w := k.close c t
  rw [dist_comm] at w
  linarith only [z,w,dist_triangle (f y) (probe a b l' r₁ f) (f x),r]

end Time

end Ricci5.A6
