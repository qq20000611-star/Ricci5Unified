import Ricci5.KummerWeightedSample

/-! # Positive homogeneity of a measured classical jet -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

theorem linear_tower (a : Smooth 1 F z) (b : z ∈ slab 1) (r : ℝ) (h : degree w ≤ 2) :
    tower 1 (r • F) w z = r * tower 1 F w z := by
  have v : Smooth 1 (fun _ => r) z := Smooth.const r
  have c (i : Ix) : ds i (fun _ => r) = 0 := by
    funext y
    simp [ds,show slice (fun _ => r) y.1 = (fun _ => r) from rfl]
  have d : rate 1 (fun _ => r) z = 0 := by simp [rate]
  change tower 1 ((fun _ => r) * F) w z = _
  rcases h.eq_or_lt with e|e
  · rcases word_two e with rfl|⟨i,j,rfl⟩
    · simp [tower,v.rate_mul a one_pos b,d]
    simp [tower,v.d2_mul a,c]
  rcases word_one (w:=w) (by omega) with rfl|⟨i,rfl⟩
  · rfl
  simp [tower,v.ds_mul a,c]

theorem linear_whole (a : ∀ z ∈ D, Smooth 1 F z) (b : D ⊆ slab 1)
    (h : Whole D (tower 1 F) 2 α M) (d : 0 ≤ r) :
    Whole D (tower 1 (r • F)) 2 α (r*M) := by
  constructor
  · intro w u x m
    rw [linear_tower (a x m) (b m) r u,abs_mul,abs_of_nonneg d]
    exact mul_le_mul_of_nonneg_left (h.sup w u x m) d
  · intro w u x m y n s p e
    rw [linear_tower (a x m) (b m) r u.le,linear_tower (a y n) (b n) r u.le,
      ←mul_sub,abs_mul,abs_of_nonneg d,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.top w u m n p e) d
  intro w u x m y n s p e j
  have l : degree w ≤ 2 := by omega
  rw [linear_tower (a x m) (b m) r l,linear_tower (a y n) (b n) r l,
    ←mul_sub,abs_mul,abs_of_nonneg d,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.time w u m n p e j) d

namespace Sample
variable {a c : Sample J}

def Multiple (r : ℝ) (a c : Sample J) := c.initial = a.initial ∧ ∀ j, c.field j = r • a.field j

theorem Multiple.bound (h : Multiple r a c) (d : 0 ≤ r) (t : a.SmoothOn)
    (p : a.Bound α M) : c.Bound α (r*M) := by
  intro j
  rw [h.1,h.2]
  exact linear_whole (t j) (sub _) (p j) d

end Sample

end Ricci5.Weighted
