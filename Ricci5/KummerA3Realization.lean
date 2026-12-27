import Ricci5.KummerA3Supported

/-! # The pointwise material PDE on the moving cylinder -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {D V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {b : Boundary D V Y}
variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
  {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {d : Ordinary b X Z} {m : Material d.problem ι H}
open scoped RealInnerProductSpace

/-- The open cylinder is described by evaluation sites. At a fixed
    material x only the germ in t,z is used for the differential
    expression. The trace uses the actual closed cylinder. -/
structure Realization (d : Ordinary b X Z) (m : Material d.problem ι H) where
  interior : Set D
  time : D → ℝ
  axis : D → ℝ
  field : X → D → ℝ → ℝ → V
  dt : X → D → V
  dz : X → D → V
  dzz : X → D → V
  transverse : X → D → V
  mode : ι → D → V
  separates : ∀ f g : Y, (∀ x ∈ interior, b.atPoint x f = b.atPoint x g) → f = g
  initial : ∀ w x, x ∈ b.initial → field w x (time x) (axis x) = 0
  lateral : ∀ w x, b.gap x = 0 → field w x (time x) (axis x) = 0
  time_deriv : ∀ w x, x ∈ interior →
    HasDerivAt (fun t => field w x t (axis x)) (dt w x) (time x)
  first : ∀ w x, x ∈ interior →
    HasDerivAt (field w x (time x)) (dz w x) (axis x)
  second : ∀ w x, x ∈ interior →
    HasDerivAt (deriv (field w x (time x))) (dzz w x) (axis x)
  operator : ∀ w x, x ∈ interior → b.atPoint x (d.P w) =
    dt w x - m.s.c (time x) • dzz w x - transverse w x
  injection : ∀ v x, x ∈ interior → b.atPoint x (d.M v) =
    ∑ i, (m.row i (time x) (axis x) v) • mode i x

namespace Realization
variable (a : Realization d m)

/-- Zero traces, the differential equation and all the horizontal
    moments, including the two time endpoints. -/
def Solves (f : Y) (w : X) (v : Z) :=
  (∀ x ∈ b.initial, a.field w x (a.time x) (a.axis x) = 0) ∧
  (∀ x, b.gap x = 0 → a.field w x (a.time x) (a.axis x) = 0) ∧
  (∀ x ∈ a.interior,
    deriv (fun t => a.field w x t (a.axis x)) (a.time x) -
    m.s.c (a.time x) • iteratedDeriv 2 (a.field w x (a.time x)) (a.axis x) -
    a.transverse w x = b.atPoint x f + ∑ i, m.row i (a.time x) (a.axis x) v • a.mode i x) ∧
  ∀ i, ∀ t ∈ Icc m.s.lo m.s.hi, ∀ z, ⟪m.q i t z,m.u w t z⟫ = 0

theorem solves_iff (f : Y) (w : X) (v : Z) :
    a.Solves f w v ↔ d.P w = f + d.M v ∧ m.constraint w := by
  unfold Solves
  simp only [iteratedDeriv_succ (n:=1),iteratedDeriv_one]
  constructor
  · rintro ⟨_,_,eq,c⟩
    refine ⟨a.separates _ _ ?_,c⟩
    intro x hx
    rw [a.operator w x hx,map_add,a.injection v x hx,← (a.time_deriv w x hx).deriv,
      ← (a.second w x hx).deriv,eq x hx]
  rintro ⟨eq,c⟩
  refine ⟨a.initial w,a.lateral w,?_,c⟩
  intro x hx
  rw [(a.time_deriv w x hx).deriv,(a.second w x hx).deriv,
    ←a.operator w x hx,eq,map_add,a.injection v x hx]

end Realization

end Ricci5.Kummer.MovingCap
