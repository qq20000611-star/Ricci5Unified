import Ricci5.KummerA1Adapted

/-! # Extension after an arbitrary positive loss in past time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


structure Seed (S T R L a : ℝ) (G : MF Ix) (Z : Scalar) (A : MF N) (φ : Position) : Prop where
  axes : Axes S T R L a G Z A
  jet : Adapted (cyl S T L) a G Z A φ

theorem Seed.restrict (h : Seed S T R L a G Z A φ) (v : r ≤ L) : Seed S T R r a G Z A φ :=
  ⟨h.axes.shrink le_rfl v,h.jet.restrict (smaller le_rfl v)⟩

theorem seed_exists (p : Fraction a) (h : 0 < R) (v : S < U)
    (g : Invariant (cyl S T R) a 3 G) :
    ∃ L, 0 < L ∧ L ≤ 1 ∧ ∃ Z A φ, Seed U T R L a G Z A φ := by
  obtain ⟨b,c,Z,A,d⟩ := axes_exist p h g
  obtain ⟨L,k,m,l,w⟩ := room_exists v c
  exact ⟨L,k,w,Z,A,construct G Z A,d.shrink v.le l,d.adapted p m⟩

theorem Seed.origin (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    φ (center z) = 0 := by
  have v := h.jet.value _ (center_in e)
  have t : axis (center z) = center z := pin_axis _ _
  rwa [t,h.axes.arc.anchor (center_in e) (pin_sp _ _),axis_zero] at v

theorem Seed.j00 (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    jac φ 0 0 (axis z) = X 0 Z z := h.jet.toFirstJet.pd_axis h.jet.map (Or.inl rfl) e

theorem Seed.jn0 (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) (i : N) :
    jac φ i.succ 0 (axis z) = 0 :=
  h.jet.toFirstJet.pd_off h.jet.map (Or.inl rfl) e i

theorem Seed.j0n (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) (i : N) :
    jac φ 0 i.succ (axis z) = 0 := h.jet.zero z e i

theorem Seed.jnn (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) (i j : N) :
    jac φ i.succ j.succ (axis z) = A i j z := h.jet.normal z e i j

end Ricci5.Kummer.AxisChart
