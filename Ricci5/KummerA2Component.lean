import Ricci5.KummerA2AxisChart

/-! # Periodic lift data and the two component parities -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

inductive Parity
  | even
  | odd

def Parity.val : Parity → ℝ
  | .even => 1
  | .odd => -1

structure Lift (L : Cover) (T : ℝ) (c : Parity) (F : Field) : Prop where
  period : ∀ v ∈ L.Λ, ∀ z ∈ slab T, F (z.1,z.2+v) = F z
  parity : ∀ z ∈ slab T, F (z.1,reflect z.2) = c.val * F z

structure Component (L : Cover) (c : Parity) (V : Tower) : Prop where
  period : ∀ v ∈ L.Λ, JetRule (translate v) 1 V
  parity : JetRule inversion c.val V

variable {L : Cover} {T : ℝ} {c : Parity} {F : Field} {V W : Tower}

theorem Lift.periodic (h : Lift L T c F) (v : E) (j : v ∈ L.Λ) :
    Transforms (translate v) 1 (extend T F) := by
  intro z
  by_cases e : z ∈ slab T
  · rw [ext_eq _ (((translate v).slab_eq T z).mpr e),ext_eq F e,
      translate_apply,h.period v j z e,one_mul]
  rw [ext_out _ (mt ((translate v).slab_eq T z).mp e),ext_out F e,mul_zero]

theorem Lift.inverted (h : Lift L T c F) :
    Transforms inversion c.val (extend T F) := by
  intro z
  by_cases e : z ∈ slab T
  · rw [ext_eq _ ((inversion.slab_eq T z).mpr e),ext_eq F e,invert_apply,h.parity z e]
  rw [ext_out _ (mt (inversion.slab_eq T z).mp e),ext_out F e,mul_zero]

namespace Component
variable (h : Component L c V)
include h

theorem add (g : Component L c W) : Component L c (V+W) :=
  ⟨fun v j => (h.period v j).add (g.period v j),h.parity.add g.parity⟩
theorem sub (g : Component L c W) : Component L c (V-W) :=
  ⟨fun v j => (h.period v j).sub (g.period v j),h.parity.sub g.parity⟩

theorem data (T : ℝ) : Lift L T c (V []) := by
  constructor
  · intro v p z _
    simpa only [translate_apply,translate_char,one_mul] using h.period v p [] z
  · intro z _
    simpa only [invert_apply,Motion.char,mul_one] using h.parity [] z

theorem vanishing {w : Word} (j : Normal w) (p : c.val * (-1:ℝ)^w.length ≠ 1)
    {z : Y} (x : z ∈ L.radius.axis) : V w z = 0 := by
  obtain ⟨v,g,u,k⟩ := (L.zero_iff z.2).mp x
  rcases L.fixed v g with a|a
  · have e := normal_vanish h.parity (h.period v a) j p u z.1
    rwa [←k,Prod.mk.eta] at e
  have e := h.period _ a w (z.1, reflect z.2)
  have r : reflect z.2 + (v - reflect v) = z.2 := by
    rw [k,←reflection_apply, map_add, reflection_apply,reflection_apply,reflect_axis]
    abel
  have b := h.parity w z
  simp only [translate_apply,r,Prod.mk.eta,translate_char,one_mul] at e
  rw [invert_apply,j.sign,←e] at b
  exact (mul_eq_zero.mp (show (c.val * (-1:ℝ)^w.length - 1) * V w z = 0 by
    rw [sub_mul,one_mul,←b,sub_self])).resolve_left (sub_ne_zero.mpr p)
end Component

end Ricci5.Kummer.AxisHeat
