import Ricci5.KummerRescalingChoice

/-! # Exact cap evaluation and change of the central angle -/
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

theorem normed (C : Core A) (c : ℝ) (j : J) (z : Y) (U : Tensor) :
    C.read c U j z = C.gain c * Reframe.record C.mass C.b C.d U
      (atTime C.shift C.radius z) (angle C.u C.radius z) (C.p+shrink L • lateral z.2) j := by
  have a : C.origin + C.radius • z.2 =
      flat (C.mass • (C.p+shrink L • lateral z.2),angle C.u C.radius z) := by
    apply (CapLens.basis C.positive).injective
    change CapLens.frame C.mass (CapLens.center C.mass C.p C.u+
      (shrink L*C.mass) • z.2) = CapLens.frame C.mass _
    rw [CapLens.location C.positive,CapLens.frame_at C.positive]
    rfl
  change C.gain c * live (CapLens.carry C.mass C.b C.d U)
    (atTime C.shift C.radius z,C.origin+C.radius • z.2) j = _
  rw [a,Reframe.carry_at C.positive]

theorem Centered.mass_eq (h : Centered W₀ σ δ θ z H i₀ d₀ C n₀) :
    (C n₀).mass = mass W₀ σ δ θ z n₀ := by
  rw [Core.mass,Core.spin,h.time,h.angle]; rfl

theorem Centered.clock_eq (h : Centered W₀ σ δ θ z H i₀ d₀ C n₀) :
    (C n₀).clockSize = clock L σ δ θ z n₀ := by
  rw [Core.clockSize,h.time,Rescaling.clock_eq _ _ h.angle]; rfl

theorem Centered.rate (h : ∀ᶠ i in p, Centered W₀ σ δ θ z H i₀ d₀ C i)
    (d : Tendsto (fun i => δ i/mass W₀ σ δ θ z i) p (𝓝 r)) :
    Tendsto (fun i => δ i/(C i).radius) p (𝓝 (r/shrink L)) := by
  apply (d.div_const (shrink L)).congr'
  filter_upwards [h] with i k
  rw [Core.radius,k.mass_eq]
  ring

end Ricci5.Rescaling
