import Ricci5.KummerSurveySlow

/-! # Parabolic zooms at the singular time and the remaining lifespan -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Event

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Survey
variable {l : ℝ}
structure EndScale (w : Batch (L:=L) e p n) (δ : ℕ → ℝ) (l : ℝ) : Prop where
  pos : ∀ᶠ i in p, 0 < δ i
  small : Tendsto δ p (𝓝 0)
  ratio : Tendsto (fun i => (w.index i).last / δ i) p (𝓝 l)

namespace EndScale
variable (a₀ : EndScale w δ l)
include a₀

theorem time_open (m : z.1 < -l^2) :
    ∀ᶠ y in joint p 1 (Puncture.mark z),
      atTime (origin (duration L) (δ y.1) z) (δ y.1) y.2 ∈ Ioo 0 (w.index y.1).T := by
  have j : Tendsto (fun y : ℕ × Y => Puncture.bias z + y.2.1)
      (joint p 1 (Puncture.mark z)) (𝓝 z.1) := by
    have h := (continuousAt_fst.tendsto.comp
      ((joint_snd (l:=(p : Filter ℕ)) (T:=1) (z:=Puncture.mark z)).mono_right
        nhdsWithin_le_nhds)).const_add (Puncture.bias z)
    simpa [Puncture.mark,Puncture.bias,sub_add_cancel,Function.comp_def] using h
  have t := (((a₀.small.comp joint_fst).pow 2).mul j).const_add (duration L)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at t
  have b := (a₀.ratio.pow 2).neg.comp (joint_fst (T:=1) (z:=Puncture.mark z))
  filter_upwards [t.eventually (lt_mem_nhds (Outside.duration_pos L)),
    j.eventually_lt b m,joint_fst.eventually a₀.pos] with y h g v
  change 0 < duration L + δ y.1^2 * (Puncture.bias z + y.2.1) at h
  change Puncture.bias z + y.2.1 < -((w.index y.1).last / δ y.1)^2 at g
  rw [div_pow,←neg_div,lt_div_iff₀ (sq_pos_of_pos v),(w.index y.1).squared] at g
  unfold atTime origin
  constructor <;> linarith

end EndScale

end Ricci5.Event
