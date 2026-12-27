import Ricci5.KummerA6Probe

/-! # Recovering every time increment from a distribution equation on the open strip -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Time
open Sewing
open scoped ContDiff
variable {a b x y l r t ε : ℝ} {f g v : ℝ → ℝ}

def Weak (a b : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → tsupport v ⊆ Ioo a b →
    (∫ t in a..b, deriv v t * f t) = -(∫ t in a..b, v t * g t)

theorem Weak.of_deriv (i : a ≤ b) (c : ContinuousOn f (Icc a b))
    (d : ContinuousOn g (Icc a b)) (p : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) :
    Weak a b f g := by
  intro v j k
  have u := j.continuous_deriv (by simp)
  have z : v a = 0 := image_eq_zero_of_notMem_tsupport fun e => (lt_irrefl _) (k e).1
  have w : v b = 0 := image_eq_zero_of_notMem_tsupport fun e => (lt_irrefl _) (k e).2
  have m : Sewing.Sub a b a b := ⟨le_rfl,i,le_rfl⟩
  have r := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt j.continuous.continuousOn
    (show ContinuousOn f (uIcc a b) by rwa [uIcc_of_le i])
    (fun t _ => (j.differentiable (by simp) t).hasDerivAt)
    (show ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt f (g t) t by
      rwa [min_eq_left i,max_eq_right i]) (m.int u.continuousOn) (m.int d)
  rw [w,z,zero_mul,zero_mul,sub_zero] at r
  apply eq_neg_of_add_eq_zero_left
  exact (intervalIntegral.integral_add (m.int (u.continuousOn.mul c))
    (m.int (j.continuous.continuousOn.mul d))).symm.trans r

theorem Weak.killed {q : ℝ → ℝ} (h : Weak a b f g) (k : Weak a b q g)
    (i : a ≤ b) (c : ContinuousOn f (Icc a b)) (d : ContinuousOn q (Icc a b)) :
    Killed a b (f-q) := by
  intro v j e
  have m : Sewing.Sub a b a b := ⟨le_rfl,i,le_rfl⟩
  have u := j.continuous_deriv (by simp)
  simp only [Pi.sub_apply,mul_sub]
  exact (intervalIntegral.integral_sub (m.int (u.continuousOn.mul c))
    (m.int (u.continuousOn.mul d))).trans
      (sub_eq_zero.mpr ((h v j e).trans (k v j e).symm))

def prim (a : ℝ) (g : ℝ → ℝ) (t : ℝ) := ∫ s in a..t, g s

theorem prim_cont (i : a ≤ b) (d : ContinuousOn g (Icc a b)) :
    ContinuousOn (prim a g) (Icc a b) := by
  have m : Sewing.Sub a b a b := ⟨le_rfl,i,le_rfl⟩
  unfold prim
  simpa only [uIcc_of_le i] using intervalIntegral.continuousOn_primitive_interval'
    (m.int d) (left_mem_uIcc (a:=a) (b:=b))

theorem prim_deriv (d : ContinuousOn g (Icc a b)) (p : t ∈ Ioo a b) :
    HasDerivAt (prim a g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (Sewing.Sub.int ⟨le_rfl,p.1.le,p.2.le⟩ d)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (d.mono Ioo_subset_Icc_self) t p)
    (d.continuousAt (Icc_mem_nhds p.1 p.2))

theorem Weak.increment (h : Weak a b f g) (c : ContinuousOn f (Icc a b))
    (d : ContinuousOn g (Icc a b)) (j : Sewing.Sub a b x y) :
    f y - f x = ∫ t in x..y, g t := by
  have i := j.left.trans (j.order.trans j.right)
  have p := prim_cont i d
  have l := h.killed (Weak.of_deriv i p d (fun _ v => prim_deriv d v)) i c p
  have e := l.constant (c.sub p) j
  simp only [Pi.sub_apply,prim] at e
  linarith only [e,intervalIntegral.integral_add_adjacent_intervals
    (Sewing.Sub.int ⟨le_rfl,j.left,j.first.2⟩ d) (j.int d)]

end Time

end Ricci5.A6
