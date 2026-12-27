import Ricci5.KummerA2ThreeJets

/-! # The full third-order exterior estimate for the regular input -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def regularCost (B a : ℝ) := roughCost B a * 6

variable {T a M B : ℝ} {F : Field} {G : Ix → Field}

theorem regularCost_pos (d : 0 < B) (p : Fraction a) : 0 < regularCost B a :=
  mul_pos (zero_lt_one.trans_le (roughCost_one d p)) (by norm_num)

namespace Refined
variable (f : Refined T a M F G) (d : 0 < B)
include f d

theorem margin : roughCost B a*M ≤ regularCost B a*M :=
  mul_le_mul_of_nonneg_right (by
    unfold regularCost
    linarith [roughCost_one d f.frac]) f.nn

theorem all_bounds : Whole (slab T) (regularJet B F G) 3 a (regularCost B a*M) := by
  have g (i) := whole_mono ((f.grad i).all_bounds d) (f.margin d)
  have b : Whole (slab T) (roughJet B F) 2 a (regularCost B a*M) := by
    rw [regularCost,mul_assoc]; exact f.base.all_bounds d
  constructor
  · intro w j
    rcases classify_three j with rfl|rfl|⟨i,rfl⟩|⟨u,i,rfl⟩
    · exact b.sup [] (by decide)
    · exact b.sup dt (by decide)
    · change Bdd _ (velocity B (G i)) _
      rw [←rough_dt]
      exact (g i).sup dt (by decide)
    rw [f.last d]
    simp only [degree_append,degree_cons,degree_nil,cost] at j
    exact (g i).sup u (by omega)
  · intro w j
    rcases classify_three j.le with rfl|rfl|⟨i,rfl⟩|⟨u,i,rfl⟩
    · simp at j
    · simp at j
    · change Osc _ (velocity B (G i)) _ _
      rw [←rough_dt]
      exact (g i).top dt rfl
    rw [f.last d]
    simp only [degree_append,degree_cons,degree_nil,cost] at j
    exact (g i).top u (by omega)
  · intro w j
    rcases classify_three (w:=w) (by omega) with rfl|rfl|⟨i,rfl⟩|⟨u,i,rfl⟩
    · simp at j
    · rw [regular_dt]
      exact (f.velocity_time d).mono (f.margin d)
    · simp [cost] at j
    rw [f.last d]
    simp only [degree_append,degree_cons,degree_nil,cost] at j
    exact (g i).time u (by omega)

theorem heat (e : T ≤ B^2) : Par T (regularJet B F G) 3 a (regularCost B a*M) :=
  ⟨f.jets d e,f.all_bounds d⟩
end Refined

end Ricci5.Kummer.AxisHeat
