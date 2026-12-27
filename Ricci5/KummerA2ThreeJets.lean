import Ricci5.KummerA2Mixed

/-! # Third-order regularity and the differentiated equation on the closed slab -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {T a M B : ℝ} {F : Field} {G : Ix → Field}

namespace Refined
variable (f : Refined T a M F G) (d : 0 < B) (e : T ≤ B^2)
include f d e

theorem jets : Jets (Icc 0 T) (regularJet B F G) 3 := by
  constructor
  · intro w l j t x
    rcases classify_three (w:=w) (by omega) with rfl|rfl|⟨i,rfl⟩|⟨u,i,rfl⟩
    · exact (f.base.jets d e).space [] (by decide) j t x
    · rw [regular_dt]
      exact (f.velocity_along d j).spatial t
    · simp [cost] at l
    · rw [←List.cons_append, f.last d i (some j :: u), f.last d i u]
      simp only [degree_append,degree_cons,degree_nil,cost] at l
      exact ((f.grad i).jets d e).space u (by omega) j t x
  · intro w l
    rcases short (w:=w) (by omega) with rfl|⟨i,rfl⟩
    · exact (f.base.jets d e).time [] (by decide)
    · change Temporal (Icc 0 T) (regularJet B F G ([]++[some i]))
        (regularJet B F G (dt++[some i]))
      rw [f.last d,f.last d]
      exact ((f.grad i).jets d e).time [] (by decide)

theorem solves : Solves T (regularJet B F G) F :=
  ⟨(f.jets d e).restrict (by exact subset_rfl) (by decide),
    (f.base.solves d e).initial,fun _ _ => congrFun (regular_P B F G) _⟩

end Refined

end Ricci5.Kummer.AxisHeat
