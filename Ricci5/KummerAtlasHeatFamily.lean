import Ricci5.KummerAtlasHeatMask

/-! # A normalized atlas of parabolic systems and small principal defects -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

open Metric

structure Regular (T α : ℝ) (q : Coeff J) (z : Y) : Prop where
  A : ∀ i j, Local T α (q.A i j) z
  B : ∀ c d i, Local T α (q.B c d i) z
  D : ∀ c d, Local T α (q.D c d) z

structure Atlas (X J : Type*) [TopologicalSpace X] (T α : ℝ) where
  frames : Set (Frame X J)
  regular : ∀ a ∈ frames, ∀ z ∈ a.map.target, z ∈ slab T → Regular T α a.q z
  smooth : ∀ a ∈ frames, ∀ b ∈ frames, ∀ x ∈ a.chart.target, a.chart.symm x ∈ b.chart.source →
    ContDiffAt ℝ ∞ (a.between b) x ∧ ∀ c d, ContDiffAt ℝ ∞ (a.matrix b c d) x
  normal : ∀ p ∈ zone T X, ∃ a ∈ frames, p ∈ a.map.source ∧
    ∀ i j, a.q.excess i j (a.map p) = 0

structure Patch (S : Atlas X J T α) (B : ℝ) where
  a : Frame X J
  frame : a ∈ S.frames
  z : Y
  r : ℝ
  pos : 0 < r
  inside : closedBall z r ⊆ a.map.target
  small : ∀ y ∈ closedBall z r, y ∈ slab T → ∀ i j, |a.q.excess i j y| ≤ allowance B α

theorem Regular.excess {q : Coeff J} (u : Regular T α q z) (i j : Ix) :
    Local T α (q.excess i j) z :=
  (u.A i j).sub (Local.const _)

variable {S : Atlas X J T α}

namespace Patch
variable (v : Patch S B)

def core : Set (ℝ × X) := v.a.map.source ∩ v.a.map ⁻¹' ball v.z (v.r/4)
def piece := closedBall v.z (v.r/2)
def big := closedBall v.z v.r
def β := (mask v.z (r:=v.r/4) (s:=v.r/2) (by linarith [v.pos]) (by linarith [v.pos])).u
def χ := (mask v.z (r:=v.r/2) (s:=v.r) (by linarith [v.pos]) (by linarith [v.pos])).u

theorem core_open : IsOpen v.core :=
  isOpen_iff_mem_nhds.mpr fun _ h => inter_mem (v.a.map.open_source.mem_nhds h.1)
    ((v.a.map.continuousAt h.1) (isOpen_ball.mem_nhds h.2))

theorem center (k : Fraction α) (p : 0 < B) (S : Atlas X J T α)
    (w : ℝ × X) (t : w ∈ zone T X) :
    ∃ v : Patch S B, w ∈ v.core := by
  obtain ⟨a,m,x,n⟩ := S.normal w t
  have f := S.regular a m _ (a.map.map_source x) (a.time.mpr t)
  have h : ∀ᶠ y in 𝓝[slab T] (a.map w), ∀ i j, |a.q.excess i j y| ≤ allowance B α :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((f.excess i j).cont k).abs.eventually (ge_mem_nhds (by
        change |a.q.excess i j (a.map w)| < _
        rw [n,abs_zero]; exact allow_pos k p))
  obtain ⟨D,d,o⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨r,g,u⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem d (a.map.open_target.mem_nhds (a.map.map_source x)))
  refine ⟨⟨a,m,_,r,g,fun _ y => (u y).2,fun y j l => ?_⟩,x,?_⟩
  · exact o ⟨(u j).1,l⟩
  exact mem_ball_self (by positivity : 0 < r/4)

end Patch

end Ricci5.AtlasHeat
