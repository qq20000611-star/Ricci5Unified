import Ricci5.KummerA1Local

/-! # Locality and order reduction in parabolic norms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


theorem B.restrict (f : B D F) (j : D' ⊆ D) : B D' F := by
  obtain ⟨C,c,h⟩ := f
  exact ⟨C,c,h.restrict j⟩
theorem B.congr (f : B D F) (j : EqOn F G D) : B D G := by
  obtain ⟨C,c,h⟩ := f
  refine ⟨C,c,?_⟩
  intro z x; rw [←j x]; exact h z x

theorem H.restrict (f : H D a F) (j : D' ⊆ D) : H D' a F := by
  obtain ⟨C,c,h⟩ := f
  exact ⟨C,c,h.restrict j⟩
theorem H.congr (f : H D a F) (j : EqOn F G D) : H D a G := by
  obtain ⟨C,c,h⟩ := f
  refine ⟨C,c,?_⟩
  intro z x y l r p v
  rw [←j x,←j l]; exact h x l p v

theorem Kt.restrict (f : Kt D a F) (j : D' ⊆ D) : Kt D' a F := by
  obtain ⟨C,c,h⟩ := f
  exact ⟨C,c,h.restrict j⟩
theorem Kt.congr (f : Kt D a F) (j : EqOn F G D) : Kt D a G := by
  obtain ⟨C,c,h⟩ := f
  refine ⟨C,c,?_⟩
  intro z x y l r p v t
  rw [←j x,←j l]; exact h x l p v t

theorem C0.restrict (h : C0 D a F) (j : D' ⊆ D) : C0 D' a F :=
  ⟨h.b.restrict j,h.h.restrict j⟩
theorem C0.congr (h : C0 D a F) (j : EqOn F G D) : C0 D a G :=
  ⟨h.b.congr j,h.h.congr j⟩

theorem Reg.restrict (f : Reg D a k F) (j : D' ⊆ D) : Reg D' a k F :=
  ⟨f.smooth.restrict j,fun w l => (f.base w l).restrict j,fun w l => (f.clock w l).restrict j⟩

theorem Reg.congr [OpenD D] (f : Reg D a k F) (j : EqOn F G D) : Reg D a k G :=
  ⟨f.smooth.congr j,fun w l => (f.base w l).congr (jet_congr j w),
    fun w l => (f.clock w l).congr (jet_congr j w)⟩

theorem Reg.suffix (f : Reg D a k F) (v : Word) (j : degree v + n ≤ k) :
    Reg D a n (jet F v) := by
  refine ⟨f.smooth.word v,fun w l => ?_,fun w l => ?_⟩ <;> rw [←jet_append]
  · exact f.base _ (by rw [degree_append]; omega)
  exact f.clock _ (by rw [degree_append]; omega)

theorem Reg.partial (f : Reg D a k F) (i : Dir) (j : cost i + n ≤ k) :
    Reg D a n (pd i F) := f.suffix [i] (by simpa using j)

theorem Reg.dx (f : Reg D a (k+1) F) (i : Ix) : Reg D a k (X i F) :=
  f.partial (some i) (by rw [cost]; omega)

theorem Reg.dt (f : Reg D a (k+2) F) : Reg D a k (Dt F) :=
  f.partial none (by rw [cost]; omega)

end Ricci5.Kummer.AxisChart
