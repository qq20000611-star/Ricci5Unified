import Ricci5.KummerRescalingWiden

/-! # Readout at fixed transverse labels without a derivative loss -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rescaling

open Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix Cylinder Upgrade Optics
variable {I : Type*} {l : Filter I} {T α : ℝ} {x : E} {z : Y} {b : Bool}
variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : I → E → V} {G : I → E → W} {v : V} {w : W} {d : I → V} {k : V → W}

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open Reading Panel CapLens
open BaseMetric (height lateral)
open Microscope (atTime angle)
open CapScale (dilate)
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {j : J} {p : Ultrafilter ℕ} {e : 0 ≤ c+1}
    {σ δ g₀ θ R : ℕ → ℝ} {a u r s t κ : ℝ} {q q' : C2} {H : ℕ → E → C2}
    {i₀ : Tip} {d₀ : Bool}

variable {W₀ : GroupData (L:=L) e p n}
variable (m : Anchor W₀ T σ δ θ g₀ z r)

variable {C : ∀ i, Core (W₀.index i)} {n₀ : ℕ} {y : Y}
    {Φ : ℕ → E → E} {A : Stage L} {U : Tensor}

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms

open Microscope (Focus)
open Kummer.Terminal Terminal.Mirror

variable {X : ℕ → E} {q₀ : ℕ → C2}

variable (b₀ : Shell W₀ σ δ θ R z)
include m b₀

theorem Anchor.line (h : Tendsto q₀ p (𝓝 q)) (d : flatNorm q = 1) (i₀ : Tip)
    (b : Bool) (j : J) :
    Good p T L.p.α z b (fun i y => factor b (δ i) * rent W₀ σ δ θ g₀ R z i *
      outside W₀ i₀ σ θ δ R (fun i _ => q₀ i) b i y j) := by
  have a := Optics.exterior W₀ (reset m.timed) m.pos (m.widen b₀ h d i₀) b j
  have u := displaced (Profile.const z.2 h) (tendsto_const_nhds (x:=(0:ℝ)))
  apply (u.pull L.p.holder m.pos a).congr
  filter_upwards [joint_fst.eventually m.timed.pos] with y v
  have t := point_eq i₀ σ R θ δ (fun i _ => q₀ i) z y.2 v
  rw [Optics.window]
  simp only [displacement,sub_self,smul_zero] at t ⊢
  rw [t]
  rfl

theorem Anchor.annulus (u₀ : Tendsto q₀ p (𝓝 q)) (d : radiusSq q = 1)
    (i₀ : Tip) (d₀ : Bool) :
    Estimate W₀ T σ δ θ (rent W₀ σ δ θ g₀ R z) R (fun i _ => q₀ i) i₀ d₀ z := by
  have u : q.2 ≠ 0 := by
    intro k
    norm_num [radiusSq,k] at d
  let f := capLift d₀ q.2
  let H : ℕ → E → C2 := fun i _ => q₀ i
  have h : Profile p z.2 H q := Profile.const _ u₀
  have k : ContDiffAt ℝ ∞ f q := ((capLift_analytic d₀ u).restrict_scalars ℝ).of_le le_top
  have a : flatNorm (f q) = 1 := (lift_norm d₀ u u).trans d
  intro b j
  apply (h.derivative k).matrix (D:=fun i _ => factor b (δ i)*rent W₀ σ δ θ g₀ R z i)
    (V:=raw W₀ σ δ θ R H i₀ d₀ b)
    (U:=outside W₀ i₀ σ θ δ R (fun i y => f (H i y)) b) L.p.holder m.pos
    (m.line b₀ (k.continuousAt.tendsto.comp u₀) a i₀ b) _ j
  filter_upwards [chart_entry b₀.small h T,joint_fst.eventually b₀.pos,
    (h.jointly T).eventually (continuousAt_snd.eventually_ne u),
    (h.jointly T).eventually ((k.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞))).eventually
      (by simp))] with y d t e s
  have g := Reframe.exterior u e t (s.differentiableAt one_ne_zero)
    (above i₀ (R y.1) (Microscope.angle (θ y.1) (δ y.1) y.2) (f (H y.1 y.2.2))) d
    (quantity W₀ b y.1) (atTime (σ y.1) (δ y.1) y.2)
  rw [axis] at g
  exact g

end Ricci5.Rescaling
