import Ricci5.KummerReadingFloor
import Ricci5.KummerLensEnvelope

/-! # Compact exterior observation parameters at a fixed stage -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

structure Probe (a : Stage L) where
  t : ℝ
  x : E
  valid : OuterPoint a t x

namespace Probe
variable (q : Probe a)

def reader (c : ℝ) := OuterPoint.reader a c q.t q.x
def shift := start a.T (span L q.x) q.t
def radius := span L q.x
def gain (c : ℝ) := (weight L c q.t q.x)⁻¹

theorem bounded : q.shift ∈ Icc 0 a.T :=
  ⟨Admits.nn,by unfold shift; linarith [q.valid.admits.end_le,sq_nonneg (span L q.x)]⟩

theorem fits : q.shift + q.radius^2 ≤ a.T := q.valid.admits.end_le

theorem range : q.radius ∈ Icc 0 physical.R := by
  have b : ρ q.x ≤ physical.R := physical.dist_bound _
  exact ⟨q.valid.admits.pos.le,by unfold radius; linarith [width L q.x,q.valid.admits.pos]⟩

theorem compact_gain (h : 0 ≤ c+1) :
    q.gain c ∈ Icc 0 (physical.R / floor a ^ (c+1)) :=
  ⟨(inv_pos.mpr (q.valid.positive _)).le,q.valid.price h⟩

def pick : E := (Outside.reduce q.x).choose

theorem compact_pick : q.pick ∈ closedBall (0:E) (2*physical.R) := (Outside.reduce q.x).choose_spec.1
theorem close : Outside.close q.x q.pick := (Outside.reduce q.x).choose_spec.2

theorem read_eq (c : ℝ) (U : Tensor) (j : J) :
    (q.reader c).view U j =
      Lens.inspect (q.gain c) q.shift q.radius q.pick (component U j) := by
  funext y
  exact congrArg (q.gain c * ·) (Outside.agree
    (Outside.close_add q.close (q.radius • y.2)) U (q.shift + q.radius^2*y.1) j)

end Probe

end Ricci5.Reading
