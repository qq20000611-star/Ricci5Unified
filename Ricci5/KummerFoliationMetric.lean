import Ricci5.KummerSpatialEinstein
import Ricci5.KummerB4Horizontal
import Ricci5.KummerB4Unspliced

/-! # From a moving transverse metric to a full five-dimensional spatial jet -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {H P : Space X → Form X} {W : Space X → X} {p : Space X} {x y z : X}
  {A : Space X → Sharp X} {I : Type*} [Fintype I] {f : Frame X I}

def stack (H : Space X → Form X) (p : Space X) := block 1 (H p)
def bundleJet (H : Space X → Form X) := spatial (stack H)
def drift (W : Space X → X) (p : Space X) : Shift X :=
  (W p,fderiv ℝ W p,fderiv ℝ (fderiv ℝ W) p)
def leaf {E : Type*} (H : Space X → E) (t : ℝ) (x : X) := H (t,x)

def embed : Lin (Form X) (Form (Space X)) :=
  bundle (block 0)
    (by intro a b; apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v; simp [block_apply])
    (by intro r a; apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v; simp [block_apply])

theorem embed_apply (a : Form X) (y z : Space X) : embed a y z = a (v y) (v z) := by
  change block 0 a y z = _
  simp [block_apply]

theorem stack_eq (H : Space X → Form X) :
    stack H = fun p => block 1 0 + embed (H p) := by
  funext p
  apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro w
  simp [stack,block_apply,embed_apply]

theorem stack_smooth {n : WithTop ℕ∞} (m : ContDiffAt ℝ n H p) :
    ContDiffAt ℝ n (stack H) p := by
  rw [stack_eq]
  exact contDiffAt_const.add (embed.contDiff.contDiffAt.comp _ m)

theorem stack_deriv (m : DifferentiableAt ℝ H p) (u : Space X) :
    (bundleJet H p).d u = embed (fderiv ℝ H p u) := by
  have c := (embed.hasFDerivAt.comp p m.hasFDerivAt).const_add (block 1 0)
  unfold bundleJet
  rw [stack_eq]
  exact DFunLike.congr_fun c.fderiv u

end Ricci5.Foliation
