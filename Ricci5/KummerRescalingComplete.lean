import Ricci5.KummerRescalingReturn

/-! # Uniform estimates in an arbitrary affine chart at any comparable scale -/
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

include m

theorem Anchor.all (h : Profile p z.2 H q) (i₀ : Tip) (d₀ : Bool) :
    Estimate W₀ T σ δ θ g₀ (mass W₀ σ δ θ z) H i₀ d₀ z := by
  rcases le_or_gt (radiusSq q) 1 with u|u
  · exact m.small h u _ _
  exact m.beyond h u _ _

theorem Anchor.resize (h : Profile p z.2 H q)
    (j : Tendsto (fun i => R i / mass W₀ σ δ θ z i) p (𝓝 a)) (l : 0 < a)
    (i₀ : Tip) (d₀ : Bool) :
    Estimate W₀ T σ δ θ g₀ R H i₀ d₀ z := by
  let D := fun i => R i/mass W₀ σ δ θ z i
  have f : ContDiff ℝ ∞ (fun v : ℝ × C2 => dilate v.1 v.2) := by
    unfold dilate; fun_prop
  have w := ((Profile.const z.2 j).prod h).comp f.contDiffAt
  have v := m.all w i₀ d₀
  have b : Profile p z.2 (fun i _ => CapLens.frame (D i)) (CapLens.frame a) :=
    Profile.const _ ((CapLens.frame_cont l).tendsto.comp j)
  apply v.pull m.pos b
  intro u
  have d : Tendsto R p (𝓝 0) := by
    have k := j.mul (collapse W₀ σ δ θ z)
    rw [mul_zero] at k
    exact k.congr' (Eventually.of_forall fun i =>
      div_mul_cancel₀ _ (Rescaling.positive W₀ σ δ θ z i).ne')
  filter_upwards [chart_entry d h T] with y e
  exact Reframe.resize (Rescaling.positive W₀ σ δ θ z y.1) e (u:=Microscope.angle (θ y.1) (δ y.1) y.2) rfl _ _ _ _

end Ricci5.Rescaling
