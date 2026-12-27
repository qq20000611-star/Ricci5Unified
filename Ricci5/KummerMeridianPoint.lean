import Ricci5.KummerMeridianTruncated
import Ricci5.KummerCanvasPlate

/-! # The affine charts carry the canonical phase connection -/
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

def polar (z : Spin × Space4) := point false z.2
def patch (d : Bool) : Sheet C2 :=
  ⟨fun z => Mark.affine z.1 z.2,fun z => Mark.innerMap' d z.1 z.2⟩

theorem patch_sound (h : Mark.Band ξ) (p : C2) (d : Bool) : (patch d).Sound ξ p :=
  ⟨Mark.bolt_smooth (p₀:=(ξ,p)) (f:=Prod.fst) (A:=Prod.snd) h contDiffAt_fst contDiffAt_snd d,
    h.affine_positive _,Eventually.of_forall fun _ => Mark.affine_symm _ _⟩

omit [FlatShape] in
theorem polar_d (m : x ∈ chart 0) (ξ η : Spin) (y : Space4) :
    fderiv ℝ polar (ξ,x) (η,y) = fderiv ℝ (point false) x y := by
  have l := (BoltFrame.smooth_point (BoltFrame.den_pos m false).ne').differentiableAt (by simp)
  exact DFunLike.congr_fun (l.hasFDerivAt.comp (ξ,x)
    (ContinuousLinearMap.snd ℝ Spin Space4).hasFDerivAt).fderiv (η,y)

omit [FlatShape] in
theorem polar_push (m : x ∈ chart 0) (ξ : Spin) (y : Space4) :
    Ribbon.push polar (ξ,x) y = fderiv ℝ (point false) x y := polar_d m _ _ _

theorem polar_field (m : x ∈ chart 0) (ξ v : Spin) :
    fderiv ℝ polar (ξ,x) (Ribbon.flow radial (ξ,x) v) =
      Mark.innerMap' false ξ (point false x) v := by
  rw [Ribbon.flow,polar_d m,lift,map_neg,angle m]
  rfl

theorem covers (h : Mark.Band ξ) (m : x ∈ chart 0) :
    Ribbon.Covers radial (patch false) polar (ξ,x) := by
  have t : ∀ᶠ z : Spin × Space4 in 𝓝 (ξ,x), Mark.Band z.1 ∧ z.2 ∈ chart 0 :=
    (continuousAt_fst.tendsto.eventually h.nearby).and
      (continuousAt_snd.tendsto.eventually ((isOpen_chart _).eventually_mem m))
  refine ⟨(BoltFrame.smooth_point (BoltFrame.den_pos m false).ne').comp _ contDiffAt_snd,?_,
    t.mono fun z j => polar_field j.2 _⟩
  filter_upwards [t] with z j
  intro y w
  rcases z with ⟨b,g⟩
  rw [polar_push j.2,polar_push j.2]
  exact (EndLocal.affine j.1 j.2 y w).symm

end Ricci5.Meridian
