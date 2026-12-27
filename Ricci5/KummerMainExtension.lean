import Ricci5.KummerMainFace

/-! # Uniform large-cylinder norm through the terminal face -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

variable {f : Fn} {M r : ℝ}

theorem Weighted.extend_bound (h : s.Weighted s.domain f M) :
    s.Weighted s.slab.strip (s.extend f) M := by
  constructor
  · intro u i
    have z := (s.continuous_weight.continuousAt.tendsto.comp (early_limit i)).rpow_const
      (Or.inr s.p.γ_pos.le)
    exact le_of_tendsto_of_tendsto (h.tendsto i).abs (z.const_mul M)
      ((early_mem i).mono fun _ x => h.1 _ x)
  intro u i v j
  apply le_of_tendsto_of_tendsto ((h.tendsto j).sub (h.tendsto i)).abs
    (s.pair_limit M (early_limit i) (early_limit j))
  filter_upwards [early_mem i,early_mem j] with _ x y using h.2 _ x _ y

theorem weight_ceiling (h : u ∈ s.slab.strip) : s.ρ u ≤ 3 :=
  le_of_tendsto (s.continuous_weight.continuousAt.tendsto.comp (early_limit h))
    ((early_mem h).mono fun _ a => bound a)

def inflation (s : Setup) := (4:ℝ)^s.p.γ
theorem inflation_pos (s : Setup) : 0 < s.inflation := by unfold inflation; positivity

theorem Weighted.source {D : Set Point} (h : s.Weighted s.slab.strip f M) (m : 0 ≤ M)
    (rp : 0 < r) (k : D ⊆ s.slab.strip) (t : ∀ u ∈ D, s.ρ u ≤ 4*r) :
    Source D f s.p.α s.p.γ r (M*s.inflation) := by
  constructor
  · intro u i
    apply (h.1 u (k i)).trans
    rw [mul_assoc,inflation,←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) rp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (σ_nn _ _ _) (t _ i) s.p.γ_pos.le) m
  intro u i v j w d e
  have b := Real.rpow_le_rpow (le_max_of_le_left (σ_nn s.p s.z u))
    (max_le (t _ i) (t _ j)) s.p.γ_gap.le
  rw [Real.mul_rpow (by norm_num) rp.le] at b
  have a : (4:ℝ)^(s.p.γ - s.p.α) ≤ s.inflation :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ s.p.holder.pos.le)
  apply (h.2 _ (k i) _ (k j)).trans
  rw [mul_assoc M s.inflation]
  have y := b.trans (mul_le_mul_of_nonneg_right a (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left y m)
    (Real.rpow_le_rpow (close_dist _ _).nn e s.p.holder.pos.le)
    (Real.rpow_nonneg (close_dist _ _).nn _) (by have := s.inflation_pos; positivity)

theorem Weighted.full (h : s.Weighted s.slab.strip f M) (m : 0 ≤ M)
    (a : periodic s.slab f) (b : evenOn s.slab f) :
    Drift.ForcingBound s.slab s.pattern f (M*s.inflation) := by
  refine ⟨mul_nonneg m s.inflation_pos.le,a,fun _ => b,?_,?_⟩
  · exact (h.source m zero_lt_one Set.Subset.rfl
      (fun _ i => (weight_ceiling i).trans (by norm_num))).unit 0
  intro c e v x
  refine h.source m x.pos (fun _ i => i.1) (fun u i => ?_)
  exact (σ_le s.p (hz:=s.hz) e u).trans
    ((x.box i).rad.trans_eq (by ring))

end Setup

end Ricci5.Kummer.Main
