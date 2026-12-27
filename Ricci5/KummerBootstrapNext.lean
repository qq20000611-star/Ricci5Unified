import Ricci5.KummerBootstrapClass

/-! # Recovering ordinary derivatives from the principal equation -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {P Q : Field → Prop} {n : ℕ} {i j : Ix}

variable {J : Type*} {q : Coeff J}

theorem rate_rule (a : Rule D P) (b : ∀ i j, P (q.A i j)) (c : ∀ i j, P (ds i (ds j F)))
    (d : P G) (h : EqOn (q.principal T F) G D) : P (rate T F) :=
  a.congr (a.add d (a.total fun i => a.total fun j => a.mul (b i j) (c i j)))
    (fun _ m => (sub_eq_iff_eq_add.mp (h m)).symm)

theorem df_class (a : ContDiffOn ℝ n (rate T F) D)
    (b : ∀ i, ContDiffOn ℝ n (ds i F) D) : ContDiffOn ℝ n (df T F) D := by
  unfold df
  apply ContDiffOn.add
  · exact a.smul contDiffOn_const
  exact ContDiffOn.sum fun i _ => (b i).smul contDiffOn_const

namespace Interior
variable (o : Interior T α D)
include o

theorem next (p : ∀ z ∈ D, pos q z)
    (a : ∀ i j, every (mixed T α D n) (q.A i j)) (f : every (high T α D) F)
    (b : every (mixed T α D n) F) (c : every (mixed T α D n) G)
    (h : EqOn (q.principal T F) G D) :
    every (mixed T α D (n+1)) F := by
  intro m
  induction m generalizing F G with
  | zero =>
    have t := rate_rule (o.mixes n) (fun i j => (a i j).first)
      (fun i j => ((b.d j).d i).first) c.first h
    exact ⟨b.first.1,(o.smooth_iff f.first).mpr (df_class t.2 (fun i => (b.d i).first.2))⟩
  | succ m ih =>
    refine ⟨ih f b c h,fun i => ?_⟩
    have e := (o.one p (fun i j => (a i j).first.1) f.first c.first.1 h i).2
    exact ih (f.d i) (b.d i)
      (rhs_rule ((o.mixes n).every o.openSet) (fun k j => (a k j).d i)
        (fun j l => (b.d l).d j) (c.d i)) e

end Interior

theorem Quasi.smooth {u f : J → Field} (sys : Quasi T α D q u f) (o : Interior T α D)
    (c : J) : ContDiffOn ℝ ∞ (u c) D := by
  have r (n : ℕ) (d : J) : every (mixed T α D n) (u d) := by
    induction n generalizing d with
    | zero => exact o.init (sys.spatial o d).down
    | succ n ih =>
      obtain ⟨a,b⟩ := sys.closed o (o.mixes n) ih
      exact o.next sys.positive a (sys.spatial o d) (ih d) (b d) (sys.equation d)
  exact contDiffOn_infty.mpr (fun n => (r n c).first.2)

end Ricci5.Bootstrap
