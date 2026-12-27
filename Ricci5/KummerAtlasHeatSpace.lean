import Ricci5.KummerAtlasHeatGradient

/-! # Recovering classical C² slices of each parametrix component -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def slice (F : Field) (t : ℝ) (x : E) := F (t,x)
def ds (i : Ix) (F : Field) (z : Y) := fderiv ℝ (slice F z.1) z.2 (e i)
def rate (T : ℝ) (F : Field) (z : Y) :=
  derivWithin (fun t => F (t,z.2)) (Icc 0 T) z.1

structure Smooth (T : ℝ) (F : Field) (z : Y) : Prop where
  space : ContDiffAt ℝ 2 (slice F z.1) z.2
  time : DifferentiableWithinAt ℝ (fun t => F (t,z.2)) (Icc 0 T) z.1

lemma all_osc (k : Fraction α) (h : Par T V 2 α M) (n : 0 ≤ M) (q : degree w ≤ 2) :
    Osc (slab T) (V w) α (6*M) := by
  rcases q.eq_or_lt with a|a
  · exact (h.estimates.top w a).mono (by linarith)
  intro z l y b r p u
  rcases le_total r 1 with v|v
  · exact (low_near h k n (by omega) l b ⟨p,v⟩ u).trans
      (by rw [←mul_assoc]; gcongr
          exact (Real.rpow_one r).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge p v k.lt.le))
  apply (abs_sub _ _).trans
  exact ((add_le_add (h.estimates.sup w q y b) (h.estimates.sup w q z l))).trans (by
    have := Real.one_le_rpow v k.pos.le; nlinarith)

namespace Tower
variable (k : Fraction α) (h : Par T V 2 α M) (n : 0 ≤ M) (a : t ∈ Icc 0 T)
include k h n a

theorem cont (q : degree w ≤ 2) : Continuous (slice (V w) t) :=
  ((all_osc k h n q).cont k.pos).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => a)

theorem frechet (q : degree w ≤ 1) :
    HasFDerivAt (slice (V w) t) (grad (fun i => V (some i :: w) (t,x))) x :=
  varying (fun i => h.jets.space _ (by omega) i t a) (fun i =>
    (cont (w:=some i::w) k h n a (by simp [cost]; omega)).continuousAt)

theorem der (q : degree w ≤ 1) :
    fderiv ℝ (slice (V w) t) = fun x => grad fun i => V (some i::w) (t,x) :=
  funext fun _ => (frechet k h n a q).fderiv

theorem once (q : degree w ≤ 1) : ContDiff ℝ 1 (slice (V w) t) := by
  rw [contDiff_one_iff_fderiv,der k h n a q]
  refine ⟨fun _ => (frechet k h n a q).differentiableAt,?_⟩
  unfold grad
  exact continuous_finsetSum _ fun i _ =>
    (cont (w:=some i::w) k h n a (by simp [cost]; omega)).smul continuous_const

theorem twice : ContDiff ℝ 2 (slice (V []) t) := by
  rw [show (2:WithTop ℕ∞) = 1+1 from one_add_one_eq_two.symm,contDiff_succ_iff_fderiv,
    der k h n a (by decide)]
  refine ⟨fun _ => (frechet k h n a (by decide : degree [] ≤ 1)).differentiableAt,by simp,?_⟩
  unfold grad
  exact ContDiff.sum fun i _ => (once (w:=[some i]) k h n a (by simp [cost])).smul contDiff_const

end Tower

end Ricci5.AtlasHeat
