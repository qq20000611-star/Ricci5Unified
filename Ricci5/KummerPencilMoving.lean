import Ricci5.KummerPencilSound

/-! # Mixed parameter regularity of the reference metric and its frozen spatial restriction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}

namespace Sheet

variable {K : E → Sheet X} {U : E → Stroke} {P : E → X} {e : E}

structure Moving (K : E → Sheet X) (e : E) (b : Spin) (x : X) : Prop where
  metric : ContDiffAt ℝ ∞ (fun p : E × Spin × X => (K p.1).metric p.2) (e,b,x)
  lift : ContDiffAt ℝ ∞ (fun p : E × Spin × X => (K p.1).lift p.2) (e,b,x)

omit [FiniteDimensional ℝ X] in
theorem Regular.moving (h : H.Regular b x) (e : E) : Moving (fun _ => H) e b x :=
  ⟨h.1.comp (e,b,x) (f:=Prod.snd) contDiffAt_snd,h.2.comp (e,b,x) (f:=Prod.snd) contDiffAt_snd⟩

namespace Moving
variable (w : Moving K e (U e).value (P e)) (d : ContDiffAt ℝ ∞ U e)
    (l : ContDiffAt ℝ ∞ P e)
include w d l

theorem products : SmoothSlots (fun a => (K a).product) U P e := by
  apply slots _ d l
  change ContDiffAt ℝ ∞ (fun p : E × Spin × X => (K p.1).product p.2) _
  simp only [product_def]
  exact contDiffAt_const.add (Foliation.embed.contDiff.contDiffAt.comp _ w.metric)

theorem jet : ContDiffAt ℝ ∞ (fun a => (K a).back (U a) (P a)) e := by
  have m := w.products d l
  change ContDiffAt ℝ ∞ (fun a => (along (K a).product (U a) (0,P a),
    first (K a).product (U a) (P a),second (K a).product (U a) (P a))) e
  simp only [centre]
  exact m.val.prodMk (m.d.prodMk m.dd)

theorem still : ContDiffAt ℝ ∞ (fun a => (K a).lock (U a) (P a)) e :=
  jet (U:=fun a => (U a).still) w (d.fst.prodMk contDiffAt_const) l

omit [FiniteDimensional ℝ X] l in
theorem shifts :
    ContDiffAt ℝ ∞ (fun p : E × Space X => along (K p.1).lift (U p.1) p.2) (e,0,P e) := by
  have c : ContDiffAt ℝ ∞ (fun p : E × Space X => U p.1) (e,0,P e) :=
    d.comp _ contDiffAt_fst
  have h : ContDiffAt ℝ ∞ (fun p : E × Spin × X => (K p.1).lift p.2)
      (e,(U e).curve 0,P e) := by rw [Stroke.at_zero]; exact w.lift
  apply h.comp (e,0,P e) (f:=fun p : E × Space X => (p.1,(U p.1).curve p.2.1,p.2.2))
  unfold Stroke.curve Stroke.value Stroke.slope Stroke.bend
  fun_prop
end Moving

end Sheet

end Ricci5.Pencil
