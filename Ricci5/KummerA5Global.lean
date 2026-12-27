import Ricci5.KummerA5Partial
import Ricci5.KummerA5Axial

/-! # Global up-to-the-boundary estimate pulled back in physical time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {f : Fn} {M N : ℝ}

theorem chain_duhamel (p : Params) (f : Fn) (j : ℕ) (s : j ≤ 2) :
    chain (duhamel p f) j = flow p f j := by
  interval_cases j <;> rfl

theorem GlobalF.forward (a : GlobalF p f M) (m : 0 ≤ M) :
    ∃ N, 0 ≤ N ∧ GlobalU p (duhamel p f) N := by
  have w := a.lift m
  let A := roughCost p.base p.α * (roughFactor p*M)
  let C := A * p.gainT^(1+p.α)
  have g := p.gain_pos
  have v : 0 ≤ A := mul_nonneg (zero_le_one.trans (roughCost_one p.base_pos p.holder))
    (mul_nonneg (roughFactor_pos _).le m)
  have n : 0 ≤ C := by unfold C; positivity
  have l := w.all_bounds p.base_pos
  have s : Partial p.strip (chain (duhamel p f)) p.α 0 1 C := by
    constructor
    · intro j k u x
      rw [chain_duhamel p f _ k,Real.one_rpow,mul_one,flow_eq]
      have eq : roughJet p.base (lifted p f) (sp j) = potential p.base (lifted p f) (sp j) := by
        cases j with
        | zero => exact rough_empty _ _
        | succ j => exact rough_space _ _ (.head 0 _)
      rw [←eq]
      exact (l.sup _ (by simpa using k) _ (up_mem x)).trans
        (le_mul_of_one_le_right v (Real.one_le_rpow p.gain_one p.holder.next.le))
    · intro u x y t h j b
      have e := l.top (sp 2) (by simp) (up_mem x) (up_mem t) (mul_pos g j)
        (up_near p ((close_dist u y).inc b))
      rw [rough_space _ _ (show HasSpace (sp 2) from second_space 0),
        Real.mul_rpow g.le j.le,←mul_assoc] at e
      rw [Real.one_rpow,mul_one,chain_duhamel p f 2 le_rfl,flow_eq,flow_eq]
      exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le p.gain_one (by linarith : p.α ≤ 1+p.α)) v)
          (by positivity))
    intro u x y t h j b eq
    have k : Close u y h := ⟨by rw [eq,sub_self,abs_zero]; exact j.le,b⟩
    have e := l.time (sp 1) (by simp) (up_mem x) (up_mem t) (mul_pos g j)
      (up_near p k) (by simp [up,eq])
    rw [rough_space _ _ (show HasSpace (sp 1) from .head 0 []),Real.mul_rpow g.le j.le,
      ←mul_assoc] at e
    rw [Real.one_rpow,mul_one]
    exact e
  have u : Source p.strip f p.α (0-2) 1 M := by
    constructor
    · rw [Real.one_rpow,mul_one]; exact a.sup
    rw [Real.one_rpow,mul_one]; exact a.osc
  have := p.speed
  exact ⟨_,by positivity,s.complete zero_lt_one n u m (duhamel_solves w.data)⟩

end Ricci5.Kummer.Terminal
