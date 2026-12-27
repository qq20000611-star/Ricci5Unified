import Ricci5.KummerLensTransport

/-! # Pullbacks of the complete parabolic two-jet, up to the initial and final faces -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

variable {m : I → Map} {w : Y}

structure Strong (l : Filter I) (T S α : ℝ) (m : I → Map) (z w : Y)
    : Prop extends Link l T S m z w where
  pace : Controlled l T α (fun i _ => (m i).speed) z
  regular : ∀ᶠ v in joint l T z, ContDiffAt ℝ 2 (m v.1).φ v.2.2
  matrix : ∀ i j, FirstBound l T α (fun n => tangent (m n).φ i j) z

namespace Strong
variable (a : Strong l T S α m z w)
include a

theorem first (b : FirstBound l S α f w) (k : Fraction α) :
    FirstBound l T α (via m f) z := by
  have h := a.arrive.eventually b.spatial
  refine ⟨?_,a.control b.value,a.tick b.time,fun i => ?_⟩
  · filter_upwards [h,a.regular] with v e r
    exact DifferentiableAt.comp v.2.2 (f:=(m v.1).φ)
      (g:=slice (f v.1) ((m v.1).clock v.2.1)) e (r.differentiableAt (by simp))
  have q (j) := (a.control (b.first j)).mul ((a.matrix i j).value.drop k.pos k.lt.le)
  apply (Controlled.total (u:=fun j n y =>
    via m (fun n => ds j (f n)) n y * tangent (m n).φ i j y) q).congr
  filter_upwards [h,a.regular] with v e r
  exact (Map.chain (m:=m v.1) (F:=f v.1) (z:=v.2) e (r.differentiableAt (by simp)) i).symm

theorem jet (b : JetBound l S α f w) (k : Fraction α) (p : 0 < T) :
    JetBound l T α (via m f) z := by
  have h := a.arrive.eventually b.smooth
  refine ⟨?_,a.first b.lower k,fun i => ?_,?_⟩
  · filter_upwards [h,a.regular,a.inside] with v e r j using Map.smooth e j r
  · have q (j) := (a.first (b.partials j) k).mul (a.matrix i j) k
    apply (FirstBound.total (u:=fun j n y =>
      via m (fun n => ds j (f n)) n y * tangent (m n).φ i j y) q).congr
    filter_upwards [a.arrive.eventually b.lower.spatial,a.regular] with v e r
    exact (Map.chain (m:=m v.1) (F:=f v.1) (z:=v.2) e (r.differentiableAt (by simp)) i).symm
  apply ((a.control b.time).mul a.pace).congr
  filter_upwards [h,a.inside,joint_snd.eventually self_mem_nhdsWithin] with v g d j
  exact (Map.rate_eq g d p j).symm

theorem envelope (b : Envelope l S α f w) (k : Fraction α) (p : 0 < T) :
    Envelope l T α (via m f) z := (a.jet (b.bound k) k p).envelope

end Strong

end Ricci5.Lens
