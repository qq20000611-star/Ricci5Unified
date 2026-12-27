import Ricci5.KummerSpanGaugeShell

/-! # Control of affine chart derivatives by the punctured exterior -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.SpanGauge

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
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock Estimate centerAt)
open CapScale (dilate)
open Heart (scale)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}
variable {Q : ℕ → C2}

namespace Family
variable (k : Family w f R Q)
include k

variable (a₀ : t ∈ Icc (0:ℝ) 1)
include a₀

open Rescaling
open Kummer.EHBolt Kummer.Forms
variable (h : ∀ᶠ i in p, 16 * (f i).mass ≤ R i)
include h

theorem line {q₀ : ℕ → C2} (a : Tendsto q₀ p (𝓝 q)) (d : flatNorm q = 1) (i₀ : Tip)
    (b : Bool) (j : J) :
    Good p 1 L.p.α (t,0) b (fun i y => Optics.factor b (R i) * gain c f R i *
      Rescaling.outside w.toArchive i₀ (start f R) (Heart.base f) R R (fun i _ => q₀ i) b i y j) := by
  have e := Optics.exterior w.toArchive (k.timed a₀) one_pos (k.exterior a₀ h a d i₀) b j
  have u := displaced (Profile.const 0 a) (tendsto_const_nhds (x:=(0:ℝ)))
  apply (u.pull L.p.holder one_pos e).congr
  filter_upwards [joint_fst.eventually k.pos] with y v
  have s := point_eq i₀ (start f R) R (Heart.base f) R (fun i _ => q₀ i) (t,0) y.2 v
  rw [Optics.window]
  simp only [displacement,sub_self,smul_zero] at s ⊢
  rw [s]
  rfl

theorem far (l : Tendsto Q p (𝓝 q)) (i₀ : Tip) (d₀ : Bool) :
    Estimate w.toArchive 1 (start f R) R (Heart.base f) (gain c f R) R (fun i _ => Q i) i₀ d₀ (t,0) := by
  have d : radiusSq q = 1 := by
    apply tendsto_nhds_unique (radiusSq_continuous.continuousAt.tendsto.comp l)
    apply tendsto_const_nhds.congr'
    filter_upwards [k.valid,h] with i b g using (b.normalized (by linarith [(f i).positive])).symm
  have u : q.2 ≠ 0 := by intro g; norm_num [radiusSq,g] at d
  let L₀ := capLift d₀ q.2
  let H : ℕ → E → C2 := fun i _ => Q i
  have q₁ : Profile p 0 H q := Profile.const _ l
  have j₀ : ContDiffAt ℝ ∞ L₀ q := ((capLift_analytic d₀ u).restrict_scalars ℝ).of_le le_top
  have a : flatNorm (L₀ q) = 1 := (lift_norm d₀ u u).trans d
  intro b j
  apply (q₁.derivative j₀).matrix (D:=fun i _ => Optics.factor b (R i)*gain c f R i)
    (V:=raw w.toArchive (start f R) R (Heart.base f) R H i₀ d₀ b)
    (U:=Rescaling.outside w.toArchive i₀ (start f R) (Heart.base f) R R (fun i y => L₀ (H i y)) b)
    L.p.holder one_pos (k.line a₀ h (j₀.continuousAt.tendsto.comp l) a i₀ b) _ j
  filter_upwards [chart_entry k.small q₁ 1,joint_fst.eventually k.pos,
    (q₁.jointly 1).eventually (continuousAt_snd.eventually_ne u),
    (q₁.jointly 1).eventually ((j₀.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞))).eventually
      (by simp))] with y d t e s
  have g := Reframe.exterior u e t (s.differentiableAt one_ne_zero)
    (above i₀ (R y.1) (Microscope.angle (Heart.base f y.1) (R y.1) y.2) (L₀ (H y.1 y.2.2))) d
    (quantity w.toArchive b y.1) (atTime (start f R y.1) (R y.1) y.2)
  rw [Rescaling.axis] at g
  exact g

end Family

end Ricci5.SpanGauge
