import Ricci5.KummerCylinderCommute

/-! # A common compact window for the data of a converging family -/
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

def ClassicalAt (T : ℝ) (F : Field) (y : Y) :=
  Smooth T F y ∧ ContinuousWithinAt F (slab T) y ∧ (y.1 = 0 → F y = 0)

def Admissible (l : Filter I) (T : ℝ) (f : I → Field) (z : Y) :=
  ∀ᶠ v in joint l T z, ClassicalAt T (f v.1) v.2

structure Input (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) : Prop where
  classicalAt : Admissible l T f z
  small : StrongDecay l T α f z
  first : ∀ i, StrongDecay l T α (fun n => ds i (f n)) z
  source : Decays l T α (fun n => heat T (f n)) z

structure WindowData (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) (R ε : ℝ) : Prop where
  pos : 0 < R
  classicalAt : ∀ᶠ n in l, ∀ y ∈ disk T z R, ClassicalAt T (f n) y
  small : Shrinks l α f (disk T z R)
  first : ∀ i, Shrinks l α (fun n => ds i (f n)) (disk T z R)
  sup : UniformlyZero l (fun n => heat T (f n)) (disk T z R)
  osc : ∀ᶠ n in l, Osc (disk T z R) (heat T (f n)) α ε

theorem disk_subset (h : D ∈ 𝓝[slab T] z) : ∃ r, 0 < r ∧ disk T z r ⊆ D := by
  obtain ⟨s,d,l⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨s/2,by positivity,Subset.trans
    (inter_subset_inter_left _ (closedBall_subset_ball (by linarith))) l⟩

theorem Input.select (p : Input l T α f z) (u : 0 < ε) :
    ∃ R, WindowData l T α f z R ε := by
  obtain ⟨A,a,B,b,c⟩ := Filter.mem_prod_iff.mp p.classicalAt
  obtain ⟨D,d,e⟩ := p.small
  choose G g h using p.first
  obtain ⟨V,v,w⟩ := p.source.fade
  obtain ⟨W,o,j⟩ := p.source.flat _ u
  have k : (⋂ i, G i) ∈ 𝓝[slab T] z := iInter_mem.mpr g
  obtain ⟨R,r,s⟩ := disk_subset (inter_mem b (inter_mem d (inter_mem k (inter_mem v o))))
  refine ⟨R,r,?_,e.restrict (fun _ m => (s m).2.1),fun i => (h i).restrict ?_,
    w.restrict (fun _ m => (s m).2.2.2.1),j.mono (fun _ t => t.restrict (fun _ m => (s m).2.2.2.2))⟩
  · filter_upwards [a] with n t y m using c (show (n,y) ∈ A ×ˢ B from ⟨t,(s m).1⟩)
  exact fun _ m => mem_iInter.mp (s m).2.2.1 i

end Ricci5.Cylinder
