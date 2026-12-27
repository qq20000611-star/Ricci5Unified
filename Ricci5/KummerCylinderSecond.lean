import Ricci5.KummerCylinderFirst

/-! # Second order regularity and identification of all limiting derivatives -/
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

variable {p : Ultrafilter I} {β : ℝ}

structure JetBound (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) : Prop where
  smooth : ∀ᶠ w in joint l T z, Smooth T (f w.1) w.2
  lower : FirstBound l T α f z
  partials : ∀ i, FirstBound l T α (fun n => ds i (f n)) z
  time : Controlled l T α (fun n => rate T (f n)) z

namespace JetBound

theorem around (b : JetBound l T α f z) :
    ∀ᶠ y in 𝓝[slab T] z, JetBound l T α f y := by
  filter_upwards [joint_near b.smooth,b.lower.around,
    eventually_all.mpr (fun i => (b.partials i).around),b.time.around]
    with y a c d e using ⟨a,c,d,e⟩

variable (b : JetBound p T α f z) (k : Fraction α)
include b k

theorem space (i : Ix) : First T α (ds i (limit p f)) z :=
  ((b.partials i).first_limit k).congr (b.lower.eq k i).symm

theorem clock (m : z ∈ slab T) (v : 0 < T) :
    DifferentiableWithinAt ℝ (fun t => limit p f (t,z.2)) (Icc 0 T) z.1 ∧
    rate T (limit p f) z = limit p (fun n => rate T (f n)) z :=
  rate_limit m v b.smooth b.lower.value b.time k.pos

theorem hess_eq (i j : Ix) :
    ds i (ds j (limit p f)) =ᶠ[𝓝[slab T] z] limit p (fun n => ds i (ds j (f n))) :=
  (same_diff (b.lower.eq k j) i).trans ((b.partials j).eq k i)

theorem clock_eq (v : 0 < T) :
    rate T (limit p f) =ᶠ[𝓝[slab T] z] limit p (fun n => rate T (f n)) := by
  filter_upwards [b.around,self_mem_nhdsWithin] with y d h using (d.clock k h v).2

theorem regular (v : 0 < T) : Second T α (limit p f) z := by
  refine ⟨?_,b.lower.first_limit k,b.space k,b.time.local_limit.congr (b.clock_eq k v).symm⟩
  filter_upwards [b.around,self_mem_nhdsWithin] with y d h
  exact ⟨twice h k (d.lower.first_limit k) (d.space k),(d.clock k h v).1⟩

end JetBound

end Ricci5.Cylinder
