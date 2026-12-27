import Ricci5.KummerRescalingInset

/-! # All components after recentering in a single affine chart -/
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

def near (W₀ : GroupData (L:=L) e p n) (C : ∀ i, Core (W₀.index i))
    (σ δ : ℕ → ℝ) (z : Y) (H : ℕ → E → C2) (b : Bool) (j : J) :=
  Lens.via (through (W₀:=W₀) σ δ (fun i => .inr (C i)) (shift C z H δ))
    (values W₀ (fun i => .inr (C i)) b j)

theorem Centered.eval (h : Centered W₀ σ δ θ z H i₀ d₀ C n₀)
    (m : dilate (mass W₀ σ δ θ z n₀) (H n₀ y.2) ∈ affineDomain) (b : Bool) (j : J) :
    near W₀ C σ δ z H b j n₀ y =
      factor b (C n₀).radius * ((C n₀).gain c *
        Reframe.record (mass W₀ σ δ θ z n₀) i₀ d₀ (quantity W₀ b n₀)
          (atTime (σ n₀) (δ n₀) y) (Microscope.angle (θ n₀) (δ n₀) y) (H n₀ y.2) j) := by
  let l := through (W₀:=W₀) σ δ (fun i => .inr (C i)) (shift C z H δ) n₀
  change factor b (C n₀).radius * (C n₀).read c _ j (l.act y) = _
  have d : atTime (C n₀).shift (C n₀).radius (l.act y) = atTime (σ n₀) (δ n₀) y :=
    time_at (W₀:=W₀) σ δ (fun i => .inr (C i)) _ _ _
  have v : (C n₀).p + shrink L • lateral (l.act y).2 = H n₀ y.2 := by
    rw [h.anchor]
    exact expand (shrink_pos L) H (fun i => δ i/(C i).radius) n₀ z.2 y.2
  have g : Circle.exp (Microscope.angle (C n₀).u (C n₀).radius (l.act y)) =
      Circle.exp (Microscope.angle (θ n₀) (δ n₀) y) :=
    circle (n₀:=n₀) (D:=fun i => δ i/(C i).radius) (κ:=shrink L)
      (C n₀).admits.pos h.angle H rfl y.2
  rw [normed,d,v,h.mass_eq,h.tip,h.side,Reframe.record,Reframe.circle m g]
  rfl

end Ricci5.Rescaling
