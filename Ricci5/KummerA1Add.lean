import Ricci5.KummerA1Restrict

/-! # Addition, subtraction, constants and bounded products -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


theorem B.const (D : Set Y) (c : ℝ) : B D (fun _ => c) :=
  B.of_bound (C:=|c|) (fun _ _ => le_rfl)
theorem B.add (f : B D F) (g : B D G) : B D (F+G) := by
  obtain ⟨_,_,u⟩ := f
  obtain ⟨_,_,v⟩ := g
  exact B.of_bound (u.add v)
theorem B.sub (f : B D F) (g : B D G) : B D (F-G) := by
  obtain ⟨_,_,u⟩ := f
  obtain ⟨_,_,v⟩ := g
  exact B.of_bound (u.sub v)

theorem H.const (D : Set Y) (a : ℝ) (c : ℝ) : H D a (fun _ => c) :=
  H.of_bound (C:=0) (by intro z x y t h p j; simp)
theorem H.add (f : H D a F) (g : H D a G) : H D a (F+G) := by
  obtain ⟨_,_,u⟩ := f
  obtain ⟨_,_,v⟩ := g
  exact H.of_bound (u.add v)
theorem H.sub (f : H D a F) (g : H D a G) : H D a (F-G) := by
  obtain ⟨_,_,u⟩ := f
  obtain ⟨_,_,v⟩ := g
  exact H.of_bound (u.sub v)

theorem Kt.const (D : Set Y) (a : ℝ) (c : ℝ) : Kt D a (fun _ => c) :=
  Kt.of_bound (C:=0) (by intro z x y t h p j u; simp)
theorem Kt.add (f : Kt D a F) (g : Kt D a G) : Kt D a (F+G) := by
  obtain ⟨_,_,u⟩ := f
  obtain ⟨_,_,v⟩ := g
  exact Kt.of_bound (u.add v)
theorem Kt.sub (f : Kt D a F) (g : Kt D a G) : Kt D a (F-G) := by
  obtain ⟨_,_,u⟩ := f
  obtain ⟨_,_,v⟩ := g
  exact Kt.of_bound (u.sub v)

theorem B.mul (f : B D F) (g : B D G) : B D (F*G) := by
  obtain ⟨C,c,u⟩ := f
  obtain ⟨M,m,v⟩ := g
  apply B.of_bound (C:=C*M)
  intro z h
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (u z h) (v z h) (abs_nonneg _) c.le

theorem C0.const (D : Set Y) (a c : ℝ) : C0 D a (fun _ => c) :=
  ⟨B.const _ _,H.const _ _ _⟩
theorem C0.add (f : C0 D a F) (g : C0 D a G) : C0 D a (F+G) :=
  ⟨f.b.add g.b,f.h.add g.h⟩
theorem C0.sub (f : C0 D a F) (g : C0 D a G) : C0 D a (F-G) :=
  ⟨f.b.sub g.b,f.h.sub g.h⟩

theorem Smooth.const (D : Set Y) (c : ℝ) : Smooth D (fun _ => c) :=
  fun _ _ => contDiffAt_const
theorem Smooth.add (f : Smooth D F) (g : Smooth D G) : Smooth D (F+G) :=
  fun _ j => (f _ j).add (g _ j)
theorem Smooth.sub (f : Smooth D F) (g : Smooth D G) : Smooth D (F-G) :=
  fun _ j => (f _ j).sub (g _ j)
theorem Smooth.mul (f : Smooth D F) (g : Smooth D G) : Smooth D (F*G) :=
  fun _ j => (f _ j).mul (g _ j)

end Ricci5.Kummer.AxisChart
