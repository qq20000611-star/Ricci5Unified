import Ricci5.KummerPipeSlab

/-! # Time translation of the punctured comparison principle -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

open Puncture (slide)
variable {b : Bool}

theorem shift (h : Heated F (slide a z)) : Heated (F ∘ slide a) z := by
  obtain ⟨u,d,k⟩ := h
  refine ⟨u,d,?_⟩
  have l := HasDerivAt.comp z.1 (h:=fun t => t+a) k
    ((hasDerivAt_id' z.1).add_const a)
  simpa [Function.comp_def,slide] using l

theorem Limit.trial (h : Limit b T M F) (p : b = true → 0 ≤ a) (s : t + a < T) :
    Trial t M (F ∘ slide a) := by
  have m : MapsTo (slide a) (side t) (area b T) := by
    intro z v
    exact ⟨(add_le_add_left v.1.2 _).trans_lt s,fun e => add_nonneg v.1.1 (p e),v.2⟩
  refine ⟨h.nn,fun _ e => (le_abs_self _).trans (h.growth _ (m e)),
    h.cont.comp (by unfold slide; fun_prop) m,?_⟩
  intro z e q
  exact shift (h.heat _ ⟨(m e).1,fun f => add_pos_of_pos_of_nonneg q (p f),e.2⟩)

theorem initial (h : Limit true T M F) (v : z ∈ area true T) : F z ≤ 0 := by
  have m : z ∈ side z.1 := ⟨⟨v.2.1 rfl,le_rfl⟩,v.2.2⟩
  have t := h.trial (a:=0) (t:=z.1) (fun _ => le_rfl) (by simpa using v.1)
  simpa [slide] using t.compare (C:=0) le_rfl (fun x e => by
    simp only [Function.comp_apply,slide,add_zero,h.start rfl x e,zero_div,le_refl]) m

end Ricci5.Pipe
