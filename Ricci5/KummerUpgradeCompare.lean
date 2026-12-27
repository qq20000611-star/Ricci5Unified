import Ricci5.KummerUpgradePenalty

/-! # Uniform comparison on the full slab for bounded solutions -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

def Adapted (T : ℝ) (q : Coeff J) :=
  ∀ z ∈ slab T, pos q z ∧ ∀ i, q.A i i z ≤ 21/20

def Bounded (T : ℝ) (F : Field) := ∃ M, Bdd (slab T) F M

structure Trial (T : ℝ) (F : Field) : Prop where
  initial : ∀ x, F (0,x) = 0
  smooth : ∀ z ∈ slab T, Smooth T F z
  cont : ContinuousOn F (slab T)
  bounded : Bounded T F

theorem Trial.sub (f : Trial T F) (g : Trial T G) : Trial T (F-G) := by
  obtain ⟨M,h⟩ := f.bounded
  obtain ⟨N,p⟩ := g.bounded
  exact ⟨fun x => by simp [f.initial x,g.initial x],fun _ a => sm_sub (f.smooth _ a)
    (g.smooth _ a), f.cont.sub g.cont,_,h.sub p⟩

theorem Trial.upper (d : Adapted T q) (f : Trial T F) (k : 0 ≤ K)
    (s : ∀ z ∈ slab T, q.principal T F z ≤ K) (x : z ∈ slab T) :
    F z ≤ K*z.1 := by
  by_contra! j
  obtain ⟨ε,p,v⟩ := penalized x j
  obtain ⟨_,b⟩ := f.bounded
  obtain ⟨y,i,a,l⟩ := attainment f.cont b k p x v
  have e : 0 < y.1 := i.1.lt_of_ne (by
    intro t
    have h := f.initial y.2
    rw [t,Prod.mk.eta] at h
    simp only [corrected,Pi.sub_apply,h,penalty,←t,mul_zero,zero_add,zero_sub] at a
    exact not_lt.mpr (neg_nonpos.mpr (mul_nonneg p.le (sq_nonneg _))) a)
  have u := maximum i e (d _ i).1
    (fun _ h => sm_sub (f.smooth _ h) (penalty_smooth K ε)) l
  have t := e.trans_le i.2
  rw [principal_sub q t i (f.smooth _ i) (penalty_smooth K ε)] at u
  exact (not_lt.mpr (s _ i)) ((penalty_lower q i t (d _ i).2 K p).trans_le (sub_nonneg.mp u))

theorem Trial.compare (t : 0 < T) (d : Adapted T q) (f : Trial T F) (g : Trial T G)
    (k : 0 ≤ K) (s : ∀ z ∈ slab T, |q.principal T F z - q.principal T G z| ≤ K)
    (x : z ∈ slab T) : |F z-G z| ≤ K*T := by
  have m := mul_le_mul_of_nonneg_left x.2 k
  apply abs_sub_le_iff.mpr
  constructor
  · apply le_trans _ m
    exact (f.sub g).upper d k (fun y h => by
      rw [principal_sub q t h (f.smooth y h) (g.smooth y h)]
      exact (le_abs_self _).trans (s y h)) x
  apply le_trans _ m
  exact (g.sub f).upper d k (fun y h => by
    rw [principal_sub q t h (g.smooth y h) (f.smooth y h)]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (s y h))) x

end Ricci5.Upgrade
