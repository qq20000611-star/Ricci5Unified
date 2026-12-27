import Ricci5.KummerCylinderTrial

/-! # Small commutator for the localized heat equation -/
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

theorem Holder.congr (p : Holder D α F M) (e : EqOn G F D) : Holder D α G M := by
  constructor
  · intro x a
    rw [e a]
    exact p.sup x a
  intro x a y b r c d
  rw [e a,e b]
  exact p.osc a b c d

theorem commutes (m : Mask z r R) (t : 0 < T) (k : Fraction α)
    (p : Shrinks l α f (disk T z R))
    (q : ∀ i, Shrinks l α (fun n => ds i (f n)) (disk T z R)) :
    Shrinks l α (fun n => commutator T m.u (f n)) (slab T) := by
  have a := p.cut (support_heat m T) (disk_compact _ _ _) k (fun _ _ => heat_local k t m.smooth)
  have b (i : Ix) := (q i).cut (support_first m T i) (disk_compact _ _ _) k
    (fun _ _ => smooth_local k (ds_smooth m.smooth i))
  exact a.sub (Shrinks.total (fun i => (b i).add (b i)))

theorem masked (m : Mask z r R) (t : 0 < T) (k : Fraction α)
    (p : Shrinks l α f (disk T z R))
    (q : ∀ i, Shrinks l α (fun n => ds i (f n)) (disk T z R))
    (d : UniformlyZero l (fun n => heat T (f n)) (disk T z R))
    (w : 0 < ε) (e : ∀ᶠ n in l, Osc (disk T z R) (heat T (f n)) α ε)
    (a : ∀ᶠ n in l, ∀ y ∈ disk T z R, Smooth T (f n) y) :
    ∀ᶠ n in l, Holder (slab T) α (heat T (m.u*f n)) (3*ε) := by
  filter_upwards [cutoff_bound m k w d e,commutes m t k p q _ w,a] with n b c u
  exact ((b.add c).mono (by linarith)).congr (heat_mask m t u)

end Ricci5.Cylinder
