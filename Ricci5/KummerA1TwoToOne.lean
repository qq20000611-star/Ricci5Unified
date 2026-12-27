import Ricci5.KummerA1ZoomFactors

/-! # Lowering the integer order of the metric estimates without losing any decay -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem Scales.spatial (m : Scales D a 2 q F) (f : Smooth D F) (i : Ix) :
    Loc1 D a (q-1) (X i F) := by
  obtain ⟨C,c,v⟩ := m
  have t : q-1-1=q-2 := by ring
  refine ⟨f.partial _,⟨C,c,fun z g => ?_⟩,fun j =>
    ⟨⟨C,c,fun z g => ?_⟩,C,c,fun z g => ?_⟩,C,c,fun z g => ?_⟩
  · have u := (v _ g).sup [some i] (by simp [cost])
    rw [show degree [some i] = 1 from rfl,Nat.cast_one] at u
    exact u
  · rw [t]
    have u := (v _ g).sup [some j,some i] (by simp [cost])
    rw [show degree [some j,some i] = 2 from rfl,Nat.cast_ofNat] at u
    exact u
  · rw [t]
    have u := (v _ g).top [some j,some i] rfl
    rw [Nat.cast_ofNat] at u
    exact u
  rw [t]
  have u := (v _ g).time [some i] rfl
  rw [Nat.cast_ofNat] at u
  exact u

theorem Scales.lower (m : Scales D a 2 q F) (p : Fraction a) (f : Smooth D F) :
    Loc1 D a q F := by
  have s := m.spatial f
  obtain ⟨C,c,v⟩ := m
  refine ⟨f,⟨C,c,fun z g => ?_⟩,fun i => ⟨(s i).b,(s i).osc p⟩,C,c,?_⟩
  · have u := (v _ g).sup [] (by simp)
    rw [degree_nil,Nat.cast_zero,sub_zero] at u
    exact u
  intro z g x e y l h d j a'
  have b := (v _ g).sup [none] (by simp [cost])
  rw [show degree [none] = 2 from rfl,Nat.cast_ofNat] at b
  have u := (f.restrict g.inside).time (back_convex _) e l a'
    (fun _ k => b _ (path_in (back_convex _) e l k))
  have r : 0 < min h (rad z) := lt_min d g.pos
  have t := short_power (q:=q-2) r (min_le_right _ _) p.two.le c.le
  rw [Real.rpow_two,show q-2+(2-(1+a))=q-1-a by ring] at t
  have P (b : ℝ) := mul_nonneg c.le (Real.rpow_nonneg g.pos.le b)
  exact u.trans ((mul_le_mul_of_nonneg_left (back_cut e l j).time (P _)).trans
    (t.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow r.le (min_le_left _ _) p.next.le)
      (P _))))

end Ricci5.Kummer.AxisChart
