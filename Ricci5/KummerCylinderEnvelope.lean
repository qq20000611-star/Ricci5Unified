import Ricci5.KummerCylinderLow

/-! # Uniform parabolic norms imply compactness of full classical jets -/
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

def Envelope (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) :=
  ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ n in l, (∀ y ∈ D, Smooth T (f n) y) ∧ Whole D (tower T (f n)) 2 α M

theorem Envelope.window (a : Envelope l T α f z) :
    ∃ R > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in l, Bounds T α (f n) z R M := by
  obtain ⟨D,d,M,p,u⟩ := a
  obtain ⟨R,r,h⟩ := disk_subset d
  exact ⟨_,r,_,p,u.mono fun _ e => ⟨p,fun y m => e.1 y (h m),e.2.restrict h⟩⟩

theorem Envelope.smooth (a : Envelope l T α f z) :
    ∀ᶠ v in joint l T z, Smooth T (f v.1) v.2 := by
  obtain ⟨D,d,M,_,u⟩ := a
  filter_upwards [joint_fst.eventually u,joint_snd.eventually d] with n h m using h.1 _ m

theorem Envelope.bound (a : Envelope l T α f z) (k : Fraction α) :
    JetBound l T α f z := by
  have h := a.smooth
  obtain ⟨R,w,M,p,u⟩ := a.window
  have d : disk T z R ∈ 𝓝[slab T] z := disk_nhds w
  have g (i) : Controlled l T 1 (fun n => ds i (f n)) z :=
    ⟨_,d,7*M,by positivity,u.mono fun _ b =>
      ⟨(b.grad i).mono (by linarith),b.osc_grad k i⟩⟩
  refine ⟨h,⟨h.mono fun _ b => b.space.differentiableAt (by simp),
      ⟨_,d,7*M,by positivity,u.mono fun _ b => ⟨b.low.mono (by linarith),b.osc⟩⟩,
      ⟨_,d,2*M,by positivity,?_⟩,fun i => (g i).drop k.pos k.lt.le⟩,
    fun i => ⟨h.mono fun _ b => dx_diff b.space i,g i,⟨_,d,M,p,?_⟩,fun j => ⟨_,d,M,p,?_⟩⟩,
    ⟨_,d,M,p,?_⟩⟩
  · exact u.mono fun _ b => ⟨b.low.mono (by linarith),
      time_drop p b.low b.tick (by linarith [k.pos]) (by linarith [k.lt])⟩
  · exact u.mono fun _ b => ⟨b.grad i,b.tick_grad i⟩
  · exact u.mono fun _ b => ⟨b.hess j i,b.estimate.top [some j,some i] (by simp [cost])⟩
  exact u.mono fun _ b => ⟨b.estimate.sup [none] (by decide),b.estimate.top [none] (by decide)⟩

end Ricci5.Cylinder
