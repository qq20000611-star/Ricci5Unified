import Ricci5.KummerA2Forward
import Ricci5.KummerA2Orders

/-! # The canonical rough solution jet, including its endpoint time derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def roughJet (B : ℝ) (F : Field) : Tower :=
  fun w => if w = dt then velocity B F else potential B F w

variable {B a M T : ℝ} {F : Field} {w : Word}

@[simp] theorem rough_empty (B F) : roughJet B F [] = potential B F [] := by
  simp [roughJet,dt]
@[simp] theorem rough_dt (B F) : roughJet B F dt = velocity B F := by
  simp [roughJet]
theorem rough_space (B F) (s : HasSpace w) : roughJet B F w = potential B F w := by
  have e : w ≠ dt := by
    rintro rfl
    obtain ⟨i,h⟩ := s
    simp [dt] at h
  simp [roughJet,e]
theorem rough_low (B F) (s : degree w ≤ 1) : roughJet B F w = potential B F w := by
  have e : w ≠ dt := by rintro rfl; simp at s
  simp [roughJet,e]

theorem rough_P (B F) : P (roughJet B F) = F := by
  funext z
  simp only [P,rough_dt,velocity,Pi.add_apply,trace₅,rough_space B F (second_space _),
    add_sub_cancel_right]

namespace Rough
variable (f : Rough T a M F) (d : 0 < B)
include f d

theorem jets (e : T ≤ B^2) : Jets (Icc 0 T) (roughJet B F) 2 := by
  constructor
  · intro w l i t _
    have p : degree w ≤ 1 := by omega
    rw [rough_low _ _ p,rough_space _ _ (.head i w)]
    exact (f.along d p i).spatial t
  · intro w l
    rw [word_zero (w:=w) (by omega),rough_empty,←show dt = [none] from rfl,rough_dt]
    exact f.temporal d e

theorem velocity_bound :
    Bdd (slab T) (velocity B F) (M+5*(basicCost B a*M)) :=
  f.sup.add ((f.trace_bound d).restrict (subset_univ _))
theorem velocity_osc :
    Osc (slab T) (velocity B F) a (M+5*(basicCost B a*M)) :=
  f.osc.add ((f.trace_osc d).restrict (subset_univ _))
end Rough

end Ricci5.Kummer.AxisHeat
