import Ricci5.KummerMicroscopeBounds

/-! # Strong vanishing of the variation of the scaled phase, including the seminorm -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Microscope

open Kummer Kummer.AxisHeat Kummer.Main Kummer.Terminal Terminal.Mirror
open Panel
open AxialFamily (stamp at_angle stamp_on)
open Outside (duration duration_pos)
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
open AtlasHeat
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c h : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

open Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T : ℝ}
  {A : I → Stage L} {a : ∀ n, Focus (A n)} {σ δ : I → ℝ} {o : Spin}

namespace Grid
variable (g : Grid l a σ δ T z)
include g

theorem cost (C M : ℝ) :
    Tendsto (fun n => M*(C*δ n/(a n).extent)^L.p.α) l (𝓝 0) := by
  have h := L.p.holder.pos
  simpa only [←mul_div_assoc,mul_zero,Real.zero_rpow h.ne'] using
    (((g.slow.const_mul C).rpow_const (Or.inr h.le)).const_mul M)

theorem flat (j : Fin 3) :
    Decays l T L.p.α (fun n y => phase (a n) (σ n) (δ n) y j - (a n).face j) z := by
  obtain ⟨C,q,D,d,b⟩ := g.local_box
  constructor
  · refine ⟨D,d,fun ε e => ?_⟩
    filter_upwards [b,(g.cost (2*C) 4096).eventually (ge_mem_nhds e)] with n m s y u
    obtain ⟨v,w⟩ := m.2.2 y u
    let U := sample (a n) (σ n) (δ n) y v
    have h : 0 < 2*C*δ n := by nlinarith [m.1]
    exact ((a n).relative U h (w.dist.trans_eq (by ring))
      (by linarith [m.2.1]) j).trans s
  intro ε e
  refine ⟨D,d,?_⟩
  filter_upwards [b,(g.cost 2 524288).eventually (ge_mem_nhds e)] with n m s x v y u h k p
  obtain ⟨v₁,v₂⟩ := m.2.2 x v
  obtain ⟨u₁,u₂⟩ := m.2.2 y u
  let V := sample (a n) (σ n) (δ n) x v₁
  let U := sample (a n) (σ n) (δ n) y u₁
  have j₁ := m.1
  have a₀ := (a n).long
  rw [sub_sub_sub_cancel_right]
  refine ((a n).box_osc V U v₂ u₂ m.2.1 (h:=2*δ n*h) (by positivity) (pair (a n) (σ n) m.1 p) j).trans ?_
  rw [mul_div_right_comm,Real.mul_rpow (by positivity) k.le,←mul_assoc]
  exact mul_le_mul_of_nonneg_right s (Real.rpow_nonneg k.le _)

end Grid

end Ricci5.Microscope
