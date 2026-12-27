import Ricci5.KummerMainCoupled
import Ricci5.KummerMainPhysical
import Ricci5.KummerMainSource

/-! # Compatibility, nondegeneracy and the exact terminal traces for one field -/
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

open Drift
variable {A τ : ℝ} {E : Triple}

def size (s : Setup) (τ : ℝ) := τ*s.width

theorem sector_div (d : 0 < τ) (h : E ∈ s.sector (s.size τ*l^2)) :
    τ⁻¹ • E ∈ s.ball l := by
  apply s.sector_ball l
  intro i
  have e : |τ⁻¹| * (s.size τ*l^2) = s.width*l^2 := by
    rw [abs_of_pos (inv_pos.mpr d),size,←mul_assoc,inv_mul_cancel_left₀ d.ne']
  refine ⟨(((h i).1.mul τ⁻¹).mono e.le),fun j x k => ?_⟩
  simp only [Pi.smul_apply,(h i).2 j _ k,smul_zero]

theorem sector_sub (d : τ ≤ 1) : s.sector (s.size τ*l^2) ⊆ s.ball l :=
  (s.sector_mono (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left s.width_pos.le d) (sq_nonneg _))).trans (s.sector_ball _)

theorem regular (h : E ∈ s.sector A) (l : ℝ) (i : Fin 3) :
    Regular s.slab s.pattern (s.field l E i) s.slab.n := by
  unfold field
  rw [Pi.add_apply,initial_form]
  exact (((models s.slab s.hz i).regular.smul _).add
    ((h i).1.regular.lower (by unfold Params.k; norm_num)))

theorem periodic_field (h : E ∈ s.sector A) (l : ℝ) (i : Fin 3) (j : Slot) :
    periodic s.slab (s.field l E i j) :=
  ((regular h l i).forward.deriv).period (regular h l i).forward.circ j

theorem even_field (h : E ∈ s.sector A) (l : ℝ) (i : Fin 3) :
    evenOn s.slab (s.field l E i .v) :=
  (regular h l i).sym (by simp [pattern])

theorem terminal_zero (h : E ∈ s.sector A) {c : ℝ} (w : s.pattern.atEvent c)
    (i : Fin 3) (j : Slot) : E i j (s.p.T,c) = 0 := by
  have t : Tendsto (fun v => E i j (v,c)) (𝓝[<] s.p.T) (𝓝 (E i j (s.p.T,c))) := by
    have k : Tendsto (fun v => (v,c)) (𝓝[<] s.p.T) (𝓝[s.slab.strip] (s.p.T,c)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
      filter_upwards [Ico_mem_nhdsLT s.time] with v e using ⟨e.1,e.2.le⟩
    exact (((h i).1.global.cont (h i).1.nn (h i).1.deriv j) _ s.slab.last).tendsto.comp k
  have d : Tendsto (fun v => s.slab.ρ c (v,c)) (𝓝[<] s.p.T) (𝓝 0) := by
    simpa [Params.ρ,slab,shorten] using
      (((continuous_const (y:=s.p.T)).sub continuous_id).sqrt.tendsto s.p.T).mono_left
        (nhdsWithin_le_nhds (s:=Iio s.p.T))
  have p : 0 < (s.slab.k:ℝ)-deg j := by
    have y : (5:ℝ) ≤ s.slab.k := by exact_mod_cast s.slab.k_ge
    linarith [deg_le j]
  have b := (d.rpow_const (Or.inr p.le)).const_mul A
  rw [Real.zero_rpow p.ne',mul_zero] at b
  apply abs_eq_zero.mp
  refine tendsto_nhds_unique t.abs (squeeze_zero' (Eventually.of_forall fun x => abs_nonneg _) ?_ b)
  filter_upwards [Ico_mem_nhdsLT s.time,d.eventually (gt_mem_nhds s.slab.radius.1)] with x hx k
  have a : Centre s.slab c (x,c) := ⟨⟨hx.1,hx.2.le⟩,s.slab.ρ_pos c hx.2,k⟩
  exact ((h i).1.near c w a).sup j _ (cyl_self a.mem (mul_pos s.slab.aperture.1 a.pos))

theorem terminal_period (h : E ∈ s.sector A) {c : ℝ} (w : s.pattern.atEvent c) (l : ℝ) :
    s.period l E (s.p.T,c) = 0 := by
  have k : Real.cos c = Real.cos s.z := Pattern.atEvent.pair_cos w
  have v (i : Fin 2) : s.base l i .v (s.p.T,c) = 0 := by
    rw [base,Main.background,seed_pair,k,sub_self,zero_pow (by
      have := s.p.n_ge; have := s.p.le_d i; omega : s.p.d i ≠ 0),mul_zero]
  funext i
  simp only [period,field,Pi.add_apply,terminal_zero h w,add_zero,Pi.zero_apply]
  fin_cases i
  · exact v 0
  · exact v 1
  · rfl

end Setup

end Ricci5.Kummer.Main
