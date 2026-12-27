import Ricci5.KummerA2Reflection
import Ricci5.KummerA2JetRule

/-! # Parity of normal traces over the axial line and its translates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def Normal (w : Word) := ∀ i ∈ w, ∃ j : Ix, j ≠ 0 ∧ i = some j
def axisPt (s : ℝ) := s • e 0

@[simp] theorem reflect_axis (s : ℝ) : reflect (axisPt s) = axisPt s := by
  rw [←reflection_apply,axisPt,map_smul,reflection_apply,reflect_basis]
  simp [reflectSign]

theorem Normal.sign {w : Word} (h : Normal w) :
    inversion.char w = (-1:ℝ)^w.length := by
  induction w with
  | nil => simp [Motion.char]
  | cons i w ih =>
    obtain ⟨j,u,rfl⟩ := h i List.mem_cons_self
    have s : Normal w := fun k v => h k (List.mem_cons_of_mem _ v)
    rw [Motion.char,ih s,List.length_cons,pow_succ']
    simp [inversion,Motion.sign,reflectSign,u]

theorem Normal.degree_eq {w : Word} (h : Normal w) : degree w = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨j,_,rfl⟩ := h i List.mem_cons_self
    rw [degree_cons,cost,ih (fun k v => h k (List.mem_cons_of_mem _ v)),List.length_cons,add_comm]

variable {w : Word} {V : Tower} {s : ℝ} {v : E}

theorem JetRule.axis (h : JetRule inversion s V) (w : Word)
    (e : s * inversion.char w ≠ 1) (u t : ℝ) :
    V w (t,axisPt u) = 0 := by
  have q := h w (t,axisPt u)
  rw [invert_apply,reflect_axis] at q
  exact (mul_eq_zero.mp (show (s * inversion.char w - 1) * V w (t,axisPt u) = 0 by
    rw [sub_mul,one_mul,←q,sub_self])).resolve_left (sub_ne_zero.mpr e)

theorem normal_vanish (h : JetRule inversion s V) (p : JetRule (translate v) 1 V)
    (l : Normal w) (e : s * (-1:ℝ)^w.length ≠ 1) (u t : ℝ) :
    V w (t,axisPt u+v) = 0 := by
  have q := p w (t,axisPt u)
  rw [translate_apply,h.axis w (by rwa [l.sign]) u t,mul_zero] at q
  exact q

end Ricci5.Kummer.AxisHeat
