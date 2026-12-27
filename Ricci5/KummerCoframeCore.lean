import Ricci5.KummerCoframeRegular

/-! # A twice differentiable metric in a varying spatial frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
open Pencil (Positive)
variable {V W E I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] {p x y z : V} {g h : V → Form V} {F : V → V} {R S : V → Lin V V}

def lift (F : V → V) (R : V → Lin V V) (p : V) :=
  (fderiv ℝ F p).comp (R p)

def bracket (R : V → Lin V V) (p x y : V) :=
  fderiv ℝ R p (R p x) y - fderiv ℝ R p (R p y) x

structure Basic (F : V → V) (R : V → Lin V V) (g h : V → Form V) (p : V) : Prop where
  base : ContDiffAt ℝ 2 F p
  frame : ContDiffAt ℝ 1 R p
  target : ContDiffAt ℝ 2 g (F p)
  source : ContDiffAt ℝ 2 h p
  positive : Positive (h p)
  sym : ∀ᶠ t in 𝓝 p, ∀ x y, g (F t) x y = g (F t) y x
  metric : ∀ᶠ t in 𝓝 p, ∀ x y, h t x y = g (F t) (lift F R t x) (lift F R t y)

structure Adapted (F : V → V) (R S : V → Lin V V) (g h : V → Form V) (p : V) : Prop
    extends Basic F R g h p where
  inverse : ContDiffAt ℝ 1 S p
  right : ∀ᶠ t in 𝓝 p, ∀ x, R t (S t x) = x
  curl : ∀ x y, ContDiffAt ℝ 1 (fun t => bracket R t x y) p
  closed : ∀ x y, fderiv ℝ (fun t => bracket R t x y) p = 0
  anchored : R p = ContinuousLinearMap.id ℝ V
  flat : fderiv ℝ R p = 0

namespace Basic
variable (b : Basic F R g h p)
include b

theorem smooth : ContDiffAt ℝ 1 (lift F R) p :=
  (b.base.fderiv_right (m:=1) (by norm_num)).clm_comp b.frame

theorem near [FiniteDimensional ℝ V] : ∀ᶠ t in 𝓝 p, Basic F R g h t := by
  filter_upwards [b.base.eventually (by simp),b.frame.eventually (by simp),
    b.base.continuousAt.eventually (b.target.eventually (by simp)),b.source.eventually (by simp),
    b.source.continuousAt.eventually b.positive.near,
    b.sym.eventually_nhds,b.metric.eventually_nhds] with t a c d e f i j
  exact ⟨a,c,d,e,f,i,j⟩

theorem derivative (x y : V) :
    fderiv ℝ (lift F R) p x y = fderiv ℝ (fderiv ℝ F) p x (R p y) +
      fderiv ℝ F p (fderiv ℝ R p x y) := by
  have d := ((b.base.fderiv_right (m:=1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_comp (b.frame.differentiableAt one_ne_zero).hasFDerivAt
  unfold lift
  rw [d.fderiv]
  exact add_comm _ _

theorem skew (x y : V) :
    fderiv ℝ (lift F R) p (R p x) y - fderiv ℝ (lift F R) p (R p y) x =
      fderiv ℝ F p (bracket R p x y) := by
  rw [b.derivative,b.derivative,b.base.isSymmSndFDerivAt (by norm_num) (R p x),
    bracket,map_sub]
  abel

end Basic

end Ricci5.Coframe
