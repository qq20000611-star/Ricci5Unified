import Ricci5.KummerA6Comparison

/-! # Recognition by an error little-o of elapsed time on short intervals -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

variable {d : ℝ → E} {δ : ℝ}

theorem short (n : ℕ) (k : Sub a b x y)
    (r : ∀ ⦃s t⦄, Sub a b s t → t-s < δ → dist (A s t) (d t-d s) ≤ D*(t-s))
    (m : (y-x) / 2^n < δ) : dist (sums A n x y) (d y-d x) ≤ D*(y-x) := by
  induction n generalizing x y with
  | zero => exact r k (by simpa using m)
  | succ n ih =>
    have o : ((y-x)/2)/2^n < δ := by rwa [div_div,←pow_succ']
    have e := ih k.leading (by rwa [show mid x y - x = (y-x)/2 by unfold mid;ring])
    have f := ih k.trailing (by rwa [show y - mid x y = (y-x)/2 by unfold mid;ring])
    have g := (dist_add_add_le _ _ _ _).trans (add_le_add e f)
    rw [show d (mid x y) - d x + (d y - d (mid x y)) = d y - d x by abel,
        show D*(mid x y-x)+D*(y-mid x y) = D*(y-x) by ring] at g
    exact g

theorem Control.touched [CompleteSpace E] (h : Control A a b C q)
    (k : Sub a b x y) (e : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃s t⦄, Sub a b s t → t-s < δ → dist (A s t) (d t-d s) ≤ ε*(t-s)) :
    value A x y = d y-d x := by
  apply dist_le_zero.mp
  have z : Tendsto (fun r : ℝ => r*(y-x)) (𝓝[>] 0) (𝓝 0) := by
    have g : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using g.mul_const (y-x)
  apply ge_of_tendsto z
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ,p,w⟩ := e _ hε
  have l : Tendsto (fun n : ℕ => (y-x) / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact le_of_tendsto ((h.limit k).dist tendsto_const_nhds)
    ((l.eventually (gt_mem_nhds p)).mono fun n u => short n k w u)

end Sewing

end Ricci5.A6
