import Ricci5.KummerParametrixEuclidean
import Ricci5.KummerA2NormOps

/-! # Time and space estimates for jets below the principal order -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

theorem temporal_estimate (p : Par T V 2 α M) (x : z ∈ slab T) (y : t ∈ Icc 0 T) :
    |V [] (t,z.2) - V [] z| ≤ M * |t-z.1| := by
  have k := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun r => V [] (r,z.2)) (f':=fun r => V dt (r,z.2))
    (p.jets.time [] (by decide) z.2) (C:=M)
    (fun r h => by rw [Real.norm_eq_abs]; exact p.estimates.sup dt le_rfl (r,z.2) h) x y
  simpa only [Real.norm_eq_abs,Prod.mk.eta] using k

theorem low_time (p : Par T V 2 α M) (k : Fraction α) (n : 0 ≤ M)
    (l : degree w ≤ 1) (x : z ∈ slab T) (q : y ∈ slab T)
    (d : ε ∈ Ioc (0:ℝ) 1) (v : Near z y ε) (a : y.2 = z.2) :
    |V w y - V w z| ≤ M*ε := by
  rcases short l with rfl|⟨i,rfl⟩
  · have h := temporal_estimate p x (show y.1 ∈ Icc 0 T from q)
    rw [←a,Prod.mk.eta] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (v.time.trans (sq_le d.1.le d.2)) n)
  apply (p.estimates.time _ (by simp [cost]) x q d.1 v a).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_le_one d.1.le d.2 (by linarith [k.pos])) n

theorem low_near (p : Par T V 2 α M) (k : Fraction α) (n : 0 ≤ M)
    (l : degree w ≤ 1) (x : z ∈ slab T) (q : y ∈ slab T)
    (d : ε ∈ Ioc (0:ℝ) 1) (v : Near z y ε) :
    |V w y - V w z| ≤ 6*(M*ε) := by
  have a := space_mean (D:=fun i => V (some i::w))
    (fun i => p.jets.space w (by omega) i y.1 q) n v.space
    (fun i u _ => p.estimates.sup _ (by simp [cost]; omega) (y.1,u) q)
  have b := low_time p k n l x (y:=(y.1,z.2)) q d
    ⟨by simpa using d.1.le,v.time⟩ rfl
  exact (abs_sub_le _ (V w (y.1,z.2)) _).trans
    ((add_le_add a b).trans (by linarith))

theorem spatial_zero (d : Jets (Icc 0 T) V 2) (m : 0 ≤ T) (v : Initial V)
    (l : degree w ≤ 2) (e : w ≠ dt) (x : E) : V w (0,x) = 0 := by
  have q {j : Word} (h : ∀ a, V j (0,a) = 0) (k : degree j + 1 ≤ 2)
      (i : Ix) (a : E) : V (some i :: j) (0,a) = 0 := by
    apply (d.space j k i 0 (left_mem_Icc.mpr m) a).unique
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall fun _ => h _)
  cases w with
  | nil => exact v _
  | cons a w =>
    cases a with
    | none =>
      simp only [degree_cons,cost] at l
      obtain rfl := word_zero (show degree w = 0 by omega)
      exact (e rfl).elim
    | some a =>
      simp only [degree_cons,cost] at l
      rcases short (show degree w ≤ 1 by omega) with rfl|⟨i,rfl⟩
      · exact q v (by decide) a x
      exact q (q v (by decide) i) (by simp [cost]) a x

end Ricci5.Parametrix
