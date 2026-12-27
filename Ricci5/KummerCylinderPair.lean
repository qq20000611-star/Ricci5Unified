import Ricci5.KummerCylinderSchauder

/-! # A two-point test for small parabolic norms on compact subsets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

structure Pair (U : Tower) (α M : ℝ) (x y : Y) : Prop where
  sup : ∀ w, degree w ≤ 2 → |U w x| ≤ M
  osc : ∀ w, degree w = 2 → ∀ r > 0, Near x y r → |U w y - U w x| ≤ M * r^α
  tick : ∀ w, degree w + 1 = 2 → ∀ r > 0, Near x y r → y.2 = x.2 →
    |U w y - U w x| ≤ M * r^(1+α)

theorem pairs : Whole D U 2 α M ↔ ∀ x ∈ D, ∀ y ∈ D, Pair U α M x y :=
  ⟨fun b _ x _ y => ⟨fun w h => b.sup w h _ x,fun w h _ t n => b.top w h x y t n,
      fun w h _ t n => b.time w h x y t n⟩,
    fun b => ⟨fun w h x m => (b x m x m).sup w h,
      fun w h x m y d _ t => (b x m y d).osc w h _ t,
      fun w h x m y d _ t => (b x m y d).tick w h _ t⟩⟩

theorem far (k : Fraction α) (q : 0 < ε) (u : 0 < δ) (j : δ ≤ 1) (h : δ ≤ dist y z)
    (a : ∀ w, degree w ≤ 2 → |U w z| ≤ ε*δ^(1+α)/2)
    (b : ∀ w, degree w ≤ 2 → |U w y| ≤ ε*δ^(1+α)/2) :
    Pair U α ε z y := by
  have i : 0 < 1+α := by linarith [k.pos]
  have d (t) (r : 0 < t) (e : Near z y t) : δ ≤ t := by
    rcases le_total 1 t with v|v
    · exact j.trans v
    rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm] at h
    exact h.trans (max_le (e.time.trans (by nlinarith)) e.space)
  have m (w) (v : degree w ≤ 2) : |U w y - U w z| ≤ ε*δ^(1+α) :=
    (abs_sub _ _).trans ((add_le_add (b _ v) (a _ v)).trans_eq (add_halves _))
  refine ⟨fun w e => (a w e).trans ?_,fun w e _ r n => (m w e.le).trans ?_,
    fun w e _ r n _ => (m w (by omega)).trans ?_⟩
  · nlinarith [Real.rpow_le_one u.le j i.le]
  · exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_ge u j (by linarith : α ≤ 1+α)).trans
        (Real.rpow_le_rpow u.le (d _ r n) k.pos.le)) q.le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow u.le (d _ r n) i.le) q.le

end Ricci5.Cylinder
