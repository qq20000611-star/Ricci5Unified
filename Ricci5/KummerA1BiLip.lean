import Ricci5.KummerA1LowerDistance

/-! # Injective charts and uniform two-sided distance bounds -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


structure BiLip (D : Set Y) (φ : Position) (C : ℝ) : Prop where
  pos : 0 < C
  lower : LowerDistance D φ C
  upper : ∀ z ∈ D, ∀ y ∈ D, y.1=z.1 → ‖φ y-φ z‖ ≤ C*‖y.2-z.2‖

theorem BiLip.restrict {C : ℝ} (v : BiLip D φ C) (m : D' ⊆ D) : BiLip D' φ C :=
  ⟨v.pos,fun _ e _ g => v.lower _ (m e) _ (m g),fun _ e _ g => v.upper _ (m e) _ (m g)⟩

theorem BiLip.injective {C : ℝ} (v : BiLip D φ C) : InjOn (lift φ) D := by
  intro z e y g h
  have b : z.1=y.1 := by exact (congrArg Prod.fst h : (lift φ z).1=(lift φ y).1)
  have r : φ z=φ y := congrArg Prod.snd h
  have l := v.lower _ g _ e b
  exact Prod.ext b (by simpa [r,sub_eq_zero] using l)

theorem RegularChart.bilip (h : RegularChart S T R L a G Z A φ)
    (p : Fraction a) (v : 0 < L) :
    ∃ r, 0 < r ∧ r ≤ L ∧ ∃ C, BiLip (cyl S T r) φ C := by
  obtain ⟨r,d,t,C,c,b⟩ := h.lower_distance p v
  obtain ⟨B,q,k⟩ := ((h.restrict t).toChart.subst.lower (by decide : 2 ≤ 3)).speed
  refine ⟨r,d,t,C+B,by positivity,fun z e y l j => ?_,fun z e y l j => ?_⟩
  · exact (b z e y l j).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have m := k z e y l
  rw [j,sub_self,abs_zero,add_zero] at m
  exact m.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Ricci5.Kummer.AxisChart
