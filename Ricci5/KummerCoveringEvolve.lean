import Ricci5.KummerCoveringSmooth

/-! # Smooth dependence of the scalar expression in a moving sheet -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open Weld (State)
variable {σ s r t α β : ℝ} {v : Spin} {u w : Stroke}
    {F P : Spin × C2 → ℝ} {H K : Sheet C2}
    {x y : C2} {p q : Room} {h : Jet Room}
    {G N : State} {d e : Balance.Data Room ℝ} {c : Change Room}
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a : D} {Q : D → Input C2} {M : D → Form Room} {J : D → Sheet C2}
    {W : D → Spin × C2 → ℝ} {U : D → Stroke} {X : D → C2}

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 360000

theorem cost_smooth {G : D → State}
    (u₀ : ContDiffAt ℝ ∞ (fun z => (G z).B) a)
    (v₀ : ContDiffAt ℝ ∞ (fun z => (G z).speed) a)
    (d₀ : Pencil.SmoothSlots W U X a) :
    ContDiffAt ℝ ∞ (fun z => cost (G z) (data (W z) (U z) (X z))) a := by
  refine (d₀.dt.sub ?_).sub (d₀.d.clm_apply v₀)
  exact ContDiffAt.sum fun i _ =>
    (d₀.dd.clm_apply (contDiffAt_const (c:=frame.e i))).clm_apply
      (u₀.clm_apply (contDiffAt_const (c:=frame.l i)))

theorem price_smooth (w₀ : Sheet.Moving J a (U a).value (X a))
    (s₀ : (J a).Sound (U a).value (X a))
    (f₀ : ContDiffAt ℝ ∞ (Function.uncurry W) (a,(U a).value,X a))
    (h₀ : M a = 0) (u₀ : ContDiffAt ℝ ∞ U a) (x₀ : ContDiffAt ℝ ∞ X a)
    (l₀ : ContDiffAt ℝ ∞ M a) :
    ContDiffAt ℝ ∞ (fun z => price (J z) (W z) (U z) (X z) (M z)) a := by
  have k := w₀.input_smooth u₀ x₀
  have p : Pencil.Positive ((J a).input (U a) (X a)).base.val := s₀.positive_base
  exact cost_smooth
    (G:=fun z => Weld.realize ((J z).input (U z) (X z)) (M z,0,0))
    (sharp_smooth k p h₀ l₀) (speed_smooth k p h₀ l₀) (Pencil.slots f₀ u₀ x₀)

end Ricci5.Covering
