import Ricci5.KummerA6WeakDerivative

/-! # Interior differentiability from continuous weak data -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Time
open Sewing
open scoped ContDiff
variable {a b x y l r t ε : ℝ} {f g v : ℝ → ℝ}

theorem deriv_of_increment
    (d : ContinuousOn g (Icc a b))
    (h : ∀ ⦃x y⦄, Sewing.Sub a b x y → f y - f x = ∫ t in x..y, g t)
    (k : t ∈ Ioo a b) : HasDerivAt f (g t) t := by
  apply ((prim_deriv d k).add_const (f a)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds k.1 k.2] with y i
  exact sub_eq_iff_eq_add.mp (h ⟨le_rfl,i.1,i.2⟩)

theorem Weak.deriv (h : Weak a b f g) (c : ContinuousOn f (Icc a b))
    (d : ContinuousOn g (Icc a b)) (k : t ∈ Ioo a b) :
    HasDerivAt f (g t) t :=
  deriv_of_increment d (fun _ _ i => h.increment c d i) k

theorem Weak.sub {u : ℝ → ℝ} (p : Weak a b f g) (q : Weak a b u v)
    (i : a ≤ b) (c : ContinuousOn f (Icc a b)) (d : ContinuousOn g (Icc a b))
    (e : ContinuousOn u (Icc a b)) (w : ContinuousOn v (Icc a b)) :
    Weak a b (f-u) (g-v) :=
  Weak.of_deriv i (c.sub e) (d.sub w) fun _ k => (p.deriv c d k).sub (q.deriv e w k)

end Time

end Ricci5.A6
