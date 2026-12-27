import Ricci5.KummerMicroscopeSlot

/-! # Uniform estimates for normalized first and second derivatives on a slow grid -/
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

variable {N : ℕ} {s₀ : Slot}

def sampleSlot (a : Focus i) (s r : ℝ) (s₀ : Slot) (j : Fin 3) (z : Y) :=
  L.field i.l i.H j s₀ (atPin L s r a.u z)

theorem Grid.differentiated (g : Grid l a σ δ T z) (d : HasOrder s₀ N) (j : Fin 3) :
    Controlled l T L.p.α (fun n y => (a n).charge N *
      sampleSlot (a n) (σ n) (δ n) s₀ j y) z := by
  obtain ⟨C,q,D,m,b⟩ := g.local_box
  refine ⟨D,m,16384,by norm_num,?_⟩
  filter_upwards [b,(g.cost 2 16384).eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 16384))] with n h f
  have e := h.1
  have u := (a n).long
  constructor
  · intro y v
    obtain ⟨k,t⟩ := h.2.2 y v
    exact ((a n).size_slot (sample (a n) (σ n) (δ n) y k) d t h.2.1 j).trans
      (by norm_num)
  intro x v y w r p k
  obtain ⟨t,b₀⟩ := h.2.2 x v
  obtain ⟨s,a₀⟩ := h.2.2 y w
  let U := sample (a n) (σ n) (δ n) x t
  let V := sample (a n) (σ n) (δ n) y s
  have l : distP U.pin V.pin ≤ 2*δ n*r := pair (a n) _ e k
  have m : 16384*((2*δ n*r)/(a n).extent)^L.p.α ≤ 16384*r^L.p.α := by
    rw [mul_div_right_comm,Real.mul_rpow (by positivity) p.le,←mul_assoc]
    exact mul_le_mul_of_nonneg_right f (Real.rpow_nonneg p.le _)
  rcases le_total V.pin.1 U.pin.1 with i|i
  · exact ((a n).cost_slot U d b₀ h.2.1 j V a₀ i (by positivity) l).trans m
  rw [abs_sub_comm]
  exact ((a n).cost_slot V d a₀ h.2.1 j U b₀ i (by positivity)
    ((distP_comm _ _).trans_le l)).trans m

end Ricci5.Microscope
