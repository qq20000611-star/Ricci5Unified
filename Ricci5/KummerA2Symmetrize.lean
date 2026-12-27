import Ricci5.KummerA2Component
import Ricci5.KummerA2Attainment
import Ricci5.KummerA2Regular
import Ricci5.KummerA2TailData

/-! # Projection of a sum-space decomposition onto an inversion character -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F H : Field} {G : Ix → Field} {D D' : Set Y}
  {T α θ p M N s : ℝ} {c : Parity} {L : Cover}

def polar (s : ℝ) (F : Field) (z : Y) :=
  (F z + s * F (inversion.apply z)) / 2

@[simp] theorem Parity.abs (c : Parity) : |c.val| = 1 := by cases c <;> simp [val]
@[simp] theorem Parity.unit (c : Parity) : c.val*c.val = 1 := by cases c <;> norm_num [val]
@[simp] theorem reflect_abs (i : Ix) : |reflectSign i| = 1 := by
  unfold reflectSign
  split <;> simp

def Cover.Stable (L : Cover) := ∀ v ∈ L.Λ, reflect v ∈ L.Λ

theorem Periodic.lift (h : Periodic L T F) (a : L.Stable) (c : Parity) :
    Lift L T c (polar c.val F) := by
  constructor
  · intro v hv z hz
    have e : reflect (z.2+v) = reflect z.2 + reflect v := reflection.map_add _ _
    have k := h _ (a v hv) (z.1,reflect z.2) hz
    simp only [polar,invert_apply,e,h v hv z hz,k]
  intro z _
  simp only [polar,invert_apply,reflect_twice]
  rw [←mul_div_assoc,mul_add,←mul_assoc,c.unit,one_mul,add_comm]

theorem polar_add (s : ℝ) (F H : Field) : polar s (F+H) = polar s F + polar s H := by
  funext z
  simp only [polar,Pi.add_apply]
  ring

theorem polar_eq (h : Lift L T c F) : EqOn (polar c.val F) F (slab T) := by
  intro z hz
  rw [polar,invert_apply,h.parity z hz,←mul_assoc,c.unit,one_mul]
  ring

theorem Near.invert {z y : Y} (h : Near z y p) : Near (inversion.apply z) (inversion.apply y) p := by
  refine ⟨?_,h.time⟩
  rw [invert_apply,invert_apply]
  change ‖reflection y.2 - reflection z.2‖ ≤ p
  rw [←map_sub,LinearIsometryEquiv.norm_map]
  exact h.space

end Ricci5.Kummer.AxisHeat
