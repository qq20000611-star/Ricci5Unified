import Ricci5.KummerRescalingMatrix

/-! # A family centered at the actual time, angle and cap radius -/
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

variable (W₀ : GroupData (L:=L) e p n)

def mass (σ δ θ : ℕ → ℝ) (z : Y) (i : ℕ) :=
  Mark.scale ((W₀.index i).path (atTime (σ i) (δ i) z) (Circle.exp (angle (θ i) (δ i) z)))

def clock (L : Setup) (σ δ θ : ℕ → ℝ) (z : Y) (i : ℕ) :=
  L.ρ (L.b+atTime (σ i) (δ i) z,angle (θ i) (δ i) z)

structure Anchor (T : ℝ) (σ δ θ g₀ : ℕ → ℝ) (z : Y) (r : ℝ) : Prop where
  pos : 0 < T
  timed : Timed p T (time W₀) σ δ z
  positive : 0 < r
  scale : Tendsto (fun i => δ i / mass W₀ σ δ θ z i) p (𝓝 r)
  cost : ∃ M, ∀ᶠ i in p, |g₀ i * (clock L σ δ θ z i)^(c+1) / mass W₀ σ δ θ z i| ≤ M

def field (σ δ θ g₀ R : ℕ → ℝ) (H : ℕ → E → C2) (i₀ : Tip) (d₀ b : Bool)
    (j : J) (i : ℕ) (z : Y) :=
  factor b (δ i)*g₀ i*Reframe.record (R i) i₀ d₀ (quantity W₀ b i)
    (atTime (σ i) (δ i) z) (angle (θ i) (δ i) z) (H i z.2) j

def Estimate (T : ℝ) (σ δ θ g₀ R : ℕ → ℝ) (H : ℕ → E → C2)
    (i₀ : Tip) (d₀ : Bool) (z : Y) :=
  ∀ b j, Good p T L.p.α z b (field W₀ σ δ θ g₀ R H i₀ d₀ b j)

theorem positive (σ δ θ : ℕ → ℝ) (z : Y) (i : ℕ) :
    0 < mass W₀ σ δ θ z i :=
  ((W₀.index i).valid.ready.band _ _).scale_pos

theorem collapse (σ δ θ : ℕ → ℝ) (z : Y) :
    Tendsto (mass W₀ σ δ θ z) p (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  filter_upwards [W₀.aperture ε h] with i u
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (positive W₀ _ _ _ _ i)]
  exact u _ _

end Ricci5.Rescaling
