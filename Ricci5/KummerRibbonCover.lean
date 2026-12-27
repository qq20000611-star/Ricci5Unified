import Ricci5.KummerRibbonChain

/-! # An isometry preserving a parameter-dependent horizontal distribution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ribbon

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X} {p : Spin × X} {u : Stroke} {b : Spin} {H : Sheet X} {K : Sheet W}
    {ψ : Spin × X → W} {f : Spin × X → E}
    {ι κ : Type*} [Fintype ι] [Fintype κ]

def push (ψ : Spin × X → W) (p : Spin × X) (y : X) := fderiv ℝ ψ p (0,y)
def ferry (ψ : Spin × X → W) (p : Spin × X) (y : Space X) : Space W := (y.1,push ψ p y.2)

structure Covers (H : Sheet X) (K : Sheet W) (ψ : Spin × X → W) (p : Spin × X) : Prop where
  smooth : ContDiffAt ℝ ∞ ψ p
  metric : ∀ᶠ z in 𝓝 p, ∀ y w, H.metric z y w =
    K.metric (pad ψ z) (push ψ z y) (push ψ z w)
  lift : ∀ᶠ z in 𝓝 p, ∀ v, fderiv ℝ ψ z (flow H z v) = K.lift (pad ψ z) v

namespace Covers
variable (a : Covers H K ψ p)
include a

theorem regular : ContDiffAt ℝ ∞ (pad ψ) p := contDiffAt_fst.prodMk a.smooth

theorem pad_d (w : Spin × X) :
    fderiv ℝ (pad ψ) p w = (w.1,fderiv ℝ ψ p w) := by
  exact DFunLike.congr_fun (((ContinuousLinearMap.fst ℝ Spin X).hasFDerivAt.prodMk
    (a.smooth.differentiableAt (by simp)).hasFDerivAt).fderiv) w

theorem path (w : Spin) :
    fderiv ℝ (pad ψ) p (flow H p w) = flow K (pad ψ p) w := by
  rw [a.pad_d,a.lift.self_of_nhds]
  rfl

theorem push_d (w : Spin × X) (y : X) :
    HasDerivAt (fun r => push ψ (ray p w r) y)
      (fderiv ℝ (fderiv ℝ ψ) p w (0,y)) 0 :=
  evald (line ((a.smooth.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)) w) (0,y)

theorem chain {g : Spin × W → E} (n : DifferentiableAt ℝ g (pad ψ p)) (w : Spin × X) :
    HasDerivAt (fun r => g (pad ψ (ray p w r)))
      (fderiv ℝ g (pad ψ p) (fderiv ℝ (pad ψ) p w)) 0 := by
  have l := line (n.comp p (a.regular.differentiableAt (by simp))) w
  rw [fderiv_comp _ n (a.regular.differentiableAt (by simp))] at l
  exact l

theorem flow_d (m : DifferentiableAt ℝ H.lift p)
    (n : DifferentiableAt ℝ K.lift (pad ψ p)) (w : Spin × X) (v : Spin) :
    fderiv ℝ K.lift (pad ψ p) (fderiv ℝ (pad ψ) p w) v =
      push ψ p (fderiv ℝ H.lift p w v) + fderiv ℝ (fderiv ℝ ψ) p w (flow H p v) := by
  have h := evald (a.chain n w) v
  have g := (line ((a.smooth.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)) w).clm_apply
    ((hasDerivAt_const 0 v).prodMk (evald (line m w) v))
  simp only [ray_zero] at g
  rw [add_comm]
  exact h.unique (g.congr_of_eventuallyEq (by
    filter_upwards [(ray_tendsto p w).eventually a.lift] with r j
    exact (j v).symm))

end Covers

end Ricci5.Ribbon
