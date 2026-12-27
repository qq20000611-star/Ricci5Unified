import Ricci5.KummerAxialFamilySecond

/-! # The full ball of perturbations stays strictly inside the marking band -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

open Kummer.Main Main.Setup PeriodFrame
variable {s : Setup} {l : ℝ} {H : Triple}

theorem strict {u : Point} (m : u ∈ s.domain) (a : 0 < l) (h : H ∈ s.ball l) :
    Mark.Band (s.period l H u) := by
  have g := ref_pos m a
  refine ⟨(by positivity : 0 < s.ref l u^2/4).trans_le (horizontal_lower m a h),?_⟩
  rw [abs_div,abs_of_pos (size_pos m a h),div_lt_iff₀ (size_pos m a h)]
  nlinarith only [vertical m a h,size_lower m a h,sq_pos_of_pos g]

theorem initial_reg (s : Setup) (l : ℝ) (i : Fin 3) :
    Terminal.Regular s.slab s.pattern (s.initial l i) s.slab.n := by
  rw [initial_form]
  exact (Main.Drift.models s.slab s.hz i).regular.smul _

theorem global (h : H ∈ s.ball l) (i : Fin 3) : ∃ M, 0 ≤ M ∧ GlobalU s.slab (s.field l H i) M := by
  obtain ⟨M,m,w⟩ := (initial_reg s l i).global
  exact ⟨_,add_nonneg m (s.budget_nn l),w.add (h i).global⟩

theorem circ (h : H ∈ s.ball l) (i : Fin 3) :
    periodic s.slab (s.field l H i .v) :=
  periodic.add (initial_reg s l i).forward.circ (h i).circ

theorem mirror (h : H ∈ s.ball l) (i : Fin 3) :
    evenOn s.slab (s.field l H i .v) := by
  intro u e
  have j : evenOn s.slab (s.initial l i .v) :=
    (initial_reg s l i).sym (by simp [Setup.pattern])
  simp only [field,Pi.add_apply,j u e,(h i).even u e]

end Ricci5.AxialFamily
