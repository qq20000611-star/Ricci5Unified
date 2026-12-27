import Ricci5.KummerCylinderRaise

/-! # The first jet of the simultaneous limit -/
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

theorem joint_near {P : I × Y → Prop} (h : ∀ᶠ w in joint l T z, P w) :
    ∀ᶠ y in 𝓝[slab T] z, ∀ᶠ w in joint l T y, P w := by
  obtain ⟨A,a,D,d,e⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [eventually_eventually_nhdsWithin.mpr d] with y b
  exact Filter.mem_prod_iff.mpr ⟨A,a,D,b,e⟩

structure FirstBound (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) : Prop where
  spatial : ∀ᶠ w in joint l T z, SpatialAt (f w.1) w.2
  value : Controlled l T 1 f z
  time : TimeControl l T α f z
  first : ∀ i, Controlled l T α (fun n => ds i (f n)) z

theorem FirstBound.around (b : FirstBound l T α f z) :
    ∀ᶠ y in 𝓝[slab T] z, FirstBound l T α f y := by
  filter_upwards [joint_near b.spatial,b.value.around,b.time.around,
    eventually_all.mpr (fun i => (b.first i).around)] with y a c d e using ⟨a,c,d,e⟩

theorem FirstBound.space (b : FirstBound p T α f z) (m : z ∈ slab T) (k : Fraction α) :
    SpatialAt (limit p f) z ∧ ∀ i, ds i (limit p f) z = limit p (fun n => ds i (f n)) z :=
  ds_limit m b.spatial b.value one_pos b.first k.pos

theorem FirstBound.eq (b : FirstBound p T α f z) (k : Fraction α) (i : Ix) :
    ds i (limit p f) =ᶠ[𝓝[slab T] z] limit p (fun n => ds i (f n)) := by
  filter_upwards [b.around,self_mem_nhdsWithin] with y d h using (d.space h k).2 i

theorem FirstBound.first_limit (b : FirstBound p T α f z) (k : Fraction α) :
    First T α (limit p f) z := by
  refine ⟨?_,(b.value.drop k.pos k.lt.le).local_limit,b.time.half,fun i =>
    (b.first i).local_limit.congr (b.eq k i).symm⟩
  filter_upwards [b.around,self_mem_nhdsWithin] with y d h using (d.space h k).1

end Ricci5.Cylinder
