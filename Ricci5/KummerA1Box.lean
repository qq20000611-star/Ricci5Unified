import Ricci5.KummerA1GaugeJet
import Ricci5.KummerA1Norm

/-! # Backward parabolic boxes with fixed aspect ratio κ = 1/8 -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



def back (z : Y) := { y : Y | Near z y (rad z / 8) ∧ y.1 ≤ z.1 }

structure Good (D : Set Y) (z : Y) : Prop where
  pos : 0 < rad z
  small : rad z ≤ 1
  inside : back z ⊆ D

theorem back_self (z : Y) : z ∈ back z :=
  ⟨Near.refl z (div_nonneg (rad_nn z) (by norm_num)), le_rfl⟩

theorem Good.mem (g : Good D z) : z ∈ D := g.inside (back_self z)
theorem Good.mono (g : Good D z) (e : D ⊆ D') : Good D' z :=
  ⟨g.pos,g.small,g.inside.trans e⟩

theorem back_rad (e : y ∈ back z) : rad y ≤ 2*rad z := by
  linarith [(rad_shift z y), e.1.space, rad_nn z]

theorem back_diam (e : x ∈ back z) (f : y ∈ back z) : Near x y (rad z) :=
  (e.1.symm.join f.1).mono (by linarith [rad_nn z])

theorem back_cut (e : x ∈ back z) (f : y ∈ back z) (j : Near x y h) :
    Near x y (min h (rad z)) := by
  rcases min_choice h (rad z) with b | b
  · rwa [b]
  rw [b]; exact back_diam e f

theorem back_mixed (e : x ∈ back z) (f : y ∈ back z) : (y.1,x.2) ∈ back z :=
  ⟨⟨e.1.space,f.1.time⟩,f.2⟩

theorem back_prod (z : Y) : back z =
    Icc (z.1 - (rad z/8)^2) z.1 ×ˢ Metric.closedBall z.2 (rad z/8) := by
  ext y
  simp only [back,mem_ofPred_eq,mem_prod,mem_Icc,Metric.mem_closedBall,dist_eq_norm]
  constructor
  · rintro ⟨n,t⟩
    exact ⟨⟨by linarith [(abs_le.mp n.time).1],t⟩,n.space⟩
  rintro ⟨⟨l,t⟩,s⟩
  exact ⟨⟨s,abs_le.mpr ⟨by linarith,by linarith [sq_nonneg (rad z/8)]⟩⟩,t⟩

theorem back_convex (z : Y) : Convex ℝ (back z) := by
  rw [back_prod]
  exact (convex_Icc _ _).prod (convex_closedBall _ _)

@[simp] theorem rad_proj (z : Y) : rad (axis z) = 0 := by simp [rad,axis]
theorem near_proj (z : Y) : Near (axis z) z (rad z) :=
  ⟨le_rfl, by simp [axis,sq_nonneg]⟩

end Ricci5.Kummer.AxisChart
