import Ricci5.KummerMeridianPoint

/-! # The cap metric and the lifted field on the support of the compensated test -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meridian

open Kummer Kummer.Residual Kummer.PeriodFrame
open ALE (Spin)
open EguchiHanson
open Pencil
variable {u : Stroke} {b t : ℝ} {x y z : Space4} {ξ : Spin}
    {ι : Type*} [Fintype ι] {i j : Fin 4} {A T : ℝ → Spin}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

open Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open BoltFrame (point)
open Kummer.AxisHeat
variable [FlatShape] {S : ℝ} {d : Bool} {p₀ : C2} {r : Tip}

theorem cap (h : Mark.Band ξ) (s : Collar.Fits S)
    (m : EndLocal.Core S ξ x) (r : Tip) :
    Ribbon.Covers radial (Canvas.plate S (.cap r false)) polar (ξ,x) := by
  have a := covers h m.regular
  have e : ∀ᶠ z : Spin × Space4 in 𝓝 (ξ,x),
      Collar.cap S false z.1 (point false z.2) = Mark.affine z.1 (point false z.2) ∧
      Collar.capShift S false z.1 (point false z.2) = Mark.innerMap' false z.1 (point false z.2) := by
    have l : ContinuousAt (fun z : Spin × Space4 => z.2 0) (ξ,x) := by fun_prop
    have k : ContinuousAt (fun z : Spin × Space4 => 64 * Mark.scale z.1) (ξ,x) :=
      continuousAt_const.mul (ContinuousAt.comp (g:=Mark.scale) (f:=Prod.fst) (x:=(ξ,x))
        h.smooth.continuousAt continuousAt_fst)
    filter_upwards [continuousAt_fst.tendsto.eventually h.nearby,
      continuousAt_snd.tendsto.eventually m.near, show ∀ᶠ z : Spin × Space4 in 𝓝 (ξ,x),
        z.2 0 < 64 * Mark.scale z.1 from (l.sub k).eventually
          (gt_mem_nhds (sub_neg.mpr m.inner)) |>.mono fun _ r => sub_neg.mp r] with z g b c
    exact Collar.near_bolt g s.pos (by rw [EndLocal.radius b.regular]; exact b.small.le)
      (by rw [EndLocal.radius b.regular]; exact c) _
  refine ⟨a.smooth,?_,?_⟩
  · filter_upwards [e,a.metric] with z k l
    intro y w
    rw [l]
    exact congrArg (fun B : Form C2 => B (Ribbon.push polar z y) (Ribbon.push polar z w)) k.1.symm
  filter_upwards [e,a.lift] with z k l
  intro w
  exact (l w).trans (DFunLike.congr_fun k.2.symm w)

theorem read (h : Mark.Band u.value) (s : Collar.Fits S)
    (m : EndLocal.Core S u.value x) (r : Tip) (y z : Space4) :
    (radial.input u x).free (Spatial.standard 4).axial (up y) (up z) =
      ((Canvas.plate S (.cap r false)).input u (point false x)).free Canvas.frame
        (up (fderiv ℝ (point false) x y)) (up (fderiv ℝ (point false) x z)) := by
  have j := (cap h s m r).free (sound h m.regular)
    (Canvas.plate_sound h s.pos _ _) BoltFrame.encode.symm (Spatial.standard 4).axial
      Canvas.frame (up y) (up z)
  simp only [Ribbon.ferry,up,ContinuousLinearMap.inr_apply,polar_push m.regular] at j
  exact j

end Ricci5.Meridian
