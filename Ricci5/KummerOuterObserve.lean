import Ricci5.KummerOuterDetermine

/-! # A set of off-axis point constraints of size at most the number of admissible controls -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t : ℝ}

def Away (t : ℝ) := {x : E // 0 < radius 0 (t,x)}
def probe (t : ℝ) (x : Away t) : Tower →ₗ[ℝ] ℝ where
  toFun U := U [] (t,x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def defaultAway (t : ℝ) : Away t :=
  ⟨e 1,keep_pos (j:=0) (by norm_num [keep,e])⟩

theorem Profile.from_probes (r : Profile U T n s) (p : t ≤ T)
    (h : ∀ x, probe t x U = 0) : ∀ w, ∀ y : Y, y.1 ≤ T → U w y = 0 := by
  have q (l : List Ix) (x : Away t) : U (letters l) (t,x.val) = 0 := by
    induction l generalizing x with
    | nil => exact h x
    | cons i l ih =>
      have a := (r.along (some i) (letters l)).spatial t x.val
      refine a.unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq ?_)
      have v : Continuous (fun u : ℝ => radius 0 (t,x.val+u • e i)) := by fun_prop
      have z := v.continuousAt (x:=0)
      filter_upwards [z.eventually (lt_mem_nhds (by simpa using x.property : (0:ℝ) <
        radius 0 (t,x.val+(0:ℝ) • e i)))] with u k
      exact ih ⟨_,k⟩
  exact Outer.determine r.along r.high (z:=(t,(defaultAway t).val)) p
    (fun w _ => r.from_space p (fun l => q l _) w)

theorem samples (n : ℕ) (s : ℝ) (p : t ≤ T) :
    ∃ a : Key n s → Away t, ∀ U : Tower, Profile U T n s →
      (∀ i, U [] (t,(a i).val) = 0) → ∀ w, ∀ y : Y, y.1 ≤ T → U w y = 0 := by
  classical
  obtain ⟨S,b,j⟩ := finite_tests (readout t n s) (probe t) (profiles T n s)
    (fun U r h x => Profile.determine r p h _ (t,x.val) p)
  have d : Fintype.card S ≤ Fintype.card (Key n s) := by
    rw [Fintype.card_coe,← Module.finrank_pi ℝ]
    exact b.trans (Submodule.finrank_le _)
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le d
  let f : Key n s → Away t := Function.extend φ Subtype.val (fun _ => defaultAway t)
  refine ⟨f,fun U r h => r.from_probes p (j U r ?_)⟩
  intro x q
  have v : f (φ ⟨x,q⟩) = x := φ.injective.extend_apply _ _ _
  have g := h (φ ⟨x,q⟩)
  rw [v] at g
  exact g

end Ricci5.Outer
