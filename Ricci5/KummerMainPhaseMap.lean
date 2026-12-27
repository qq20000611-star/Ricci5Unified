import Ricci5.KummerMainSector
import Ricci5.KummerMainStepContinuous

/-! # The three-component period map in physical coordinates for a compact product -/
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

theorem initial_form (s : Setup) (l : ℝ) (i : Fin 3) :
    s.initial l i = l^2 • Drift.background s.slab s.pattern i := by
  fin_cases i
  · rfl
  · rfl
  · exact (smul_zero (l^2)).symm

def PhaseEquation (s : Setup) (l : ℝ) (E W : Triple) (B : Fn) (F : Fin 3 → Fn) :=
  ∀ i, ∀ u ∈ s.slab.strip, heat s.slab (s.field l W i) u =
    F i u + B u * s.field l E i .z u

structure Admits (s : Setup) (A δ : ℝ) : Prop where
  pos : 0 < δ
  fixed : ∃ M : ℝ, 0 < M ∧
    (∀ i, ModelBound s.slab s.hz (Drift.background s.slab s.pattern i) (leadingJet s.slab s.hz i) M) ∧
    outputCost s.slab s.pattern δ δ A M ≤ A

theorem admits (s : Setup) {A : ℝ} (a : 0 < A) : ∃ δ, s.Admits A δ := by
  obtain ⟨M,m,k⟩ := Drift.uniform s.slab s.hz
  have c : Continuous (fun δ => outputCost s.slab s.pattern δ δ A M) := by
    unfold outputCost inputCost
    fun_prop
  have y : outputCost s.slab s.pattern 0 0 A M < A := by
    simpa only [outputCost,inputCost,mul_zero,zero_mul,add_zero] using a
  have g := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨δ,t,b⟩ := (eventually_mem_nhdsWithin.and (g.eventually (ge_mem_nhds y))).exists
  exact ⟨δ,t,M,m,k,b⟩

structure SourceData (s : Setup) (l δ : ℝ) (B : Fn) (F : Fin 3 → Fn) : Prop where
  speed : Speed s.slab B δ
  force : ∀ i, ForcingBound s.slab s.pattern (F i) (δ*l^2)

variable {A δ : ℝ} {Λ : Type*} [TopologicalSpace Λ]

theorem phase_map (h : s.Admits A δ) {B : Λ → Fn} {F : Λ → Fin 3 → Fn}
    (x : ∀ j, s.SourceData l δ (B j) (F j))
    (cb : OnOpen s.slab B) (cf : ∀ i, OnOpen s.slab (fun j => F j i))
    (E : Λ → s.sector (A*l^2)) (c : Continuous E) :
    ∃ W : Λ → s.sector (A*l^2), Continuous W ∧
      ∀ j, s.PhaseEquation l (E j) (W j) (B j) (F j) := by
  obtain ⟨M,_,k,d⟩ := h.fixed
  have r (i) (j) := rhs_bound (k i) (x j).speed ((E j).2 i).1 ((x j).force i)
  let V : Λ → Triple := fun j i => step (r i j).datum
  have v (j) : V j ∈ s.sector (A*l^2) := fun i =>
    ⟨(step_bound (r i j).datum (k i) (x j).speed (r i j)).mono
      (mul_le_mul_of_nonneg_right d (sq_nonneg _)),step_off (r i j).datum⟩
  refine ⟨fun j => ⟨V j,v j⟩,Continuous.subtype_mk ?_ _,?_⟩
  · exact continuous_pi fun i => step_continuous (fun j => (x j).speed) cb (cf i)
      ((continuous_apply i).comp c.subtype_val) (r i)
  intro j i u y
  unfold field
  rw [Pi.add_apply,Pi.add_apply,initial_form]
  exact step_eq (r i j).datum (k i) y

end Setup

end Ricci5.Kummer.Main
