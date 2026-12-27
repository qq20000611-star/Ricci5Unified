import Ricci5.KummerCompensateDrift

/-! # Classical parabolic horizontal derivatives of heat coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Compensate

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {I : Type*} [Fintype I] {A ξ : I → Field}

variable {b : Ix → Field} {Z : I → Ix → Field}

def Vertical (Z : I → Ix → Field) (ξ : I → Field) :=
  ∀ d j, (Z d j = 0) ∨ ∀ l, Still j (ξ l)

structure Germ (T α : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (F : Field) (z : Y) : Prop where
  frac : Fraction α
  time : 0 < T
  point : z ∈ slab T
  after : 0 < z.1
  vertical : Vertical Z ξ
  near : ∀ᶠ y in 𝓝[slab T] z, PhaseFrame T α q b Z ξ y ∧ Heat T α q b Z ξ F y

namespace Germ
variable (g : Germ T α q b Z ξ F z)
include g

theorem eventually : ∀ᶠ y in 𝓝[slab T] z, Germ T α q b Z ξ F y := by
  have c : ∀ᶠ y in 𝓝[slab T] z, 0 < y.1 :=
    (continuous_fst.continuousWithinAt) (lt_mem_nhds g.after)
  filter_upwards [self_mem_nhdsWithin,c,eventually_eventually_nhdsWithin.mpr g.near]
    with y a u v using ⟨g.frac,g.time,a,u,g.vertical,v⟩

theorem equation :
    ∀ᶠ y in 𝓝[slab T] z, ShiftedEquation T α q (along Z F) ξ F (advect b F) y :=
  g.near.mono fun _ h => h.1.shift h.2

theorem fibre (c : ∀ d, Still j (ξ d)) :
    Second T α (ds j F) z ∧
    q.principal T (ds j F) z =
      transSource T q j (along Z F) ξ (advect b F) z + variation q j F z :=
  ShiftedEquation.transverse g.frac g.time g.point g.after g.equation c

theorem vector (d : I) : Second T α (along Z F d) z := by
  refine Second.total (f:=fun j y => Z d j y * ds j F y) g.time fun j => ?_
  rcases g.vertical d j with e|c
  · simp only [e,Pi.zero_apply,zero_mul]
    exact Second.const 0
  have a := (g.near.self_of_nhdsWithin g.point).1.vector d j
  exact a.mul (g.fibre c).1 g.time

theorem gain (i : Ix) :
    Second T α (horizontal i Z ξ F) z ∧
    q.principal T (horizontal i Z ξ F) z =
      ds i (advect b F) z + fluctuation T q i (along Z F) ξ F z :=
  ShiftedEquation.full g.frac g.time g.point g.after g.equation
    (fun d => g.eventually.mono fun _ h => h.vector d) i

end Germ

end Ricci5.Compensate
