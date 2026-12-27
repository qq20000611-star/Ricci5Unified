import Ricci5.KummerRescalingLateral

/-! # Exterior control followed by the local inverse of the twofold cover -/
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

def outside (W₀ : GroupData (L:=L) e p n) (i₀ : Tip) (σ θ δ R : ℕ → ℝ) (H : ℕ → E → C2)
    (b : Bool) (i : ℕ) (y : Y) : Fibre :=
  live (component (quantity W₀ b i)) (point i₀ σ R θ δ H i y)

include m

theorem Anchor.punctured (h : Profile p z.2 H q) (d : 1 < flatNorm q) (i₀ : Tip)
    (b : Bool) (j : J) :
    Good p T L.p.α z b (fun i y => factor b (δ i)*g₀ i*
      outside W₀ i₀ σ θ δ (mass W₀ σ δ θ z) H b i y j) := by
  have a := Optics.exterior W₀ (reset m.timed) m.pos (m.outer h d i₀) b j
  have v : Tendsto (fun i => mass W₀ σ δ θ z i/δ i) p (𝓝 r⁻¹) := by
    simpa only [inv_div] using m.scale.inv₀ m.positive.ne'
  apply ((displaced h v).pull L.p.holder m.pos a).congr
  filter_upwards [joint_fst.eventually m.timed.pos] with y e
  rw [Optics.window,point_eq _ _ _ _ _ _ _ _ e]
  rfl

theorem Anchor.beyond (h : Profile p z.2 H q) (d : 1 < radiusSq q) (i₀ : Tip) (d₀ : Bool) :
    Estimate W₀ T σ δ θ g₀ (mass W₀ σ δ θ z) H i₀ d₀ z := by
  have u : q.2 ≠ 0 := by
    intro k
    norm_num [radiusSq,k] at d
  let f := capLift d₀ q.2
  have k : ContDiffAt ℝ ∞ f q := ((capLift_analytic d₀ u).restrict_scalars ℝ).of_le le_top
  have a : 1 < flatNorm (f q) := (lift_norm d₀ u u).symm ▸ d
  let R := mass W₀ σ δ θ z
  intro b j
  apply (h.derivative k).matrix (D:=fun i _ => factor b (δ i)*g₀ i) (V:=raw W₀ σ δ θ R H i₀ d₀ b)
    (U:=outside W₀ i₀ σ θ δ R (fun i y => f (H i y)) b) L.p.holder m.pos
    (m.punctured (h.comp k) a i₀ b) _ j
  filter_upwards [chart_entry (collapse W₀ σ δ θ z) h T,
    (h.jointly T).eventually (continuousAt_snd.eventually_ne u),
    (h.jointly T).eventually ((k.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞))).eventually
      (by simp))] with y m e s
  have g := Reframe.exterior u e (Rescaling.positive W₀ σ δ θ z y.1)
    (s.differentiableAt one_ne_zero)
    (above i₀ (R y.1) (Microscope.angle (θ y.1) (δ y.1) y.2) (f (H y.1 y.2.2))) m
    (quantity W₀ b y.1) (atTime (σ y.1) (δ y.1) y.2)
  rw [axis] at g
  exact g

end Ricci5.Rescaling
