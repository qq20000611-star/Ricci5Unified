import Ricci5.KummerA2RestTop

/-! # The scaled C²⁺ᵅ remainder bound, including boxes meeting the initial face -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {T a θ M t B : ℝ} {F : Field} {D : Set Y}

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B) (k : T ≤ B^2)
include f d k

theorem scaled (v : Patch r T t D) :
    Scaled D (rest r B F) 2 a (3+θ) t (annularCost B a θ*M) := by
  have m := f.nn
  have g := v.pos
  have u : (3:ℝ)+θ-2 = 1+θ := by ring
  constructor
  · intro w j
    rcases lt_or_eq_of_le j with l|l
    · intro z x
      have h : r.ρ z.2 ≤ 4*t := by linarith [v.radial z x]
      rcases short (w:=w) (by omega) with rfl|⟨i,rfl⟩
      · simp only [degree_nil,Nat.cast_zero,sub_zero]
        exact (f.value d g h).trans (by gcongr; exact f.exp.annular B _ (.inr (.inl rfl)))
      simp only [degree_cons,degree_nil,cost,add_zero,Nat.cast_one,
        show (3:ℝ)+θ-1=2+θ by ring]
      exact (f.first d g h (.head i []) rfl).trans
        (by gcongr; exact f.exp.annular B _ (.inr (.inr (.inl rfl))))
    simp only [l,Nat.cast_ofNat,u]
    exact (f.topScale d v k l).sup
  · intro w l
    simp only [Nat.cast_ofNat,u]
    exact (f.topScale d v k l).osc
  · intro w l
    obtain ⟨i,rfl⟩ := word_one (w:=w) (by omega)
    simp only [Nat.cast_ofNat,u]
    exact (f.restTick d v (.head i []) rfl).mono
      (by gcongr; exact f.exp.annular B _ (.inr (.inr (.inr rfl))))

theorem annular (z : Y) (p : 0 < r.ρ z.2) :
    Scaled (box T z (r.ρ z.2 / 8)) (rest r B F) 2 a (3+θ) (r.ρ z.2)
      (annularCost B a θ*M) :=
  f.scaled d k (small_patch r T z p)
end Weighted

end Ricci5.Kummer.AxisHeat
