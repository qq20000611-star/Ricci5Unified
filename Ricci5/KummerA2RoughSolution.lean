import Ricci5.KummerA2HeatJet

/-! # Global zero-initial heat estimate with space-time Hölder forcing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def roughCost (B a : ℝ) := 1 + 5 * basicCost B a

def Initial (V : Tower) := ∀ x : E, V [] (0,x) = 0

structure Solves (T : ℝ) (V : Tower) (F : Field) : Prop where
  derivatives : Jets (Icc 0 T) V 2
  initial : Initial V
  equation : EqOn (P V) F (slab T)

variable {B a M T : ℝ} {F : Field} {w : Word}

theorem roughCost_one (d : 0 < B) (p : Fraction a) : 1 ≤ roughCost B a := by
  unfold roughCost; linarith [basicCost_pos d p]

namespace Rough
variable (f : Rough T a M F) (d : 0 < B)
include f d

theorem room : basicCost B a * M ≤ roughCost B a * M := by
  apply mul_le_mul_of_nonneg_right _ f.nn
  unfold roughCost
  linarith [basicCost_pos d f.frac]

theorem all_bounds : Whole (slab T) (roughJet B F) 2 a (roughCost B a*M) := by
  have e : M+5*(basicCost B a*M) = roughCost B a*M := by unfold roughCost; ring
  constructor
  · intro w j
    rcases lt_or_eq_of_le j with l|l
    · rw [rough_low _ _ (w:=w) (by omega)]
      apply Bdd.mono _ (f.room d)
      apply Bdd.restrict _ (subset_univ _)
      rcases short (w:=w) (by omega) with rfl|⟨i,rfl⟩
      · exact f.empty_bound d
      exact f.space_bound d (.head i _) j
    rcases second_order l with rfl|s
    · rw [rough_dt,←e]; exact f.velocity_bound d
    rw [rough_space _ _ s]
    exact ((f.space_bound d s j).mono (f.room d)).restrict (subset_univ _)
  · intro w j
    rcases second_order j with rfl|s
    · rw [rough_dt,←e]; exact f.velocity_osc d
    rw [rough_space _ _ s]
    exact ((f.hessian d s j).mono (f.room d)).restrict (subset_univ _)
  · intro w j
    obtain ⟨i,rfl⟩ := word_one (w:=w) (by omega)
    rw [rough_space _ _ (.head i [])]
    exact ((f.partial_time d (.head i []) rfl).mono (f.room d)).restrict (subset_univ _)

theorem solves (e : T ≤ B^2) : Solves T (roughJet B F) F :=
  ⟨f.jets d e,fun x => by rw [rough_empty]; exact f.at_zero d _ le_rfl,
    fun _ _ => congrFun (rough_P B F) _⟩

theorem heat (e : T ≤ B^2) : Par T (roughJet B F) 2 a (roughCost B a*M) :=
  ⟨f.jets d e,f.all_bounds d⟩
end Rough

end Ricci5.Kummer.AxisHeat
