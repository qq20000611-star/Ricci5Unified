import Ricci5.KummerRescalingCentral

/-! # Hölder and jet estimates through a change of normalized frames -/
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

omit [FlatShape] in
theorem Profile.matrix {A : I → E → End} {B : End} {U V : I → Y → Fibre} {D : I → Y → ℝ}
    (h : Profile l z.2 A B) (k : Fraction α) (t : 0 < T)
    (a : ∀ j, Good l T α z b (fun i y => D i y * U i y j))
    (d : ∀ᶠ y in joint l T z, V y.1 y.2 = assign (A y.1 y.2.2) (U y.1 y.2))
    (j : J) : Good l T α z b (fun i y => D i y * V i y j) := by
  apply (Rescaling.matrix (U:=fun j i y => D i y * U i y j) k t h a j).congr
  filter_upwards [d] with y f
  rw [f]
  exact congrFun (map_smul (assign (A y.1 y.2.2)) (D y.1 y.2) (U y.1 y.2)) j

omit [FlatShape] in
theorem Profile.derivative {f : C2 → C2} (h : Profile p x H q) (d : ContDiffAt ℝ ∞ f q) :
    Profile p x (fun i y => Reframe.lift (fderiv ℝ f (H i y))) (Reframe.lift (fderiv ℝ f q)) :=
  h.comp (k:=fun v => Reframe.lift (fderiv ℝ f v))
    (Reframe.smooth.contDiffAt.comp _ (d.fderiv_right (m:=∞) (by simp)))

def raw (W₀ : GroupData (L:=L) e p n) (σ δ θ R : ℕ → ℝ) (H : ℕ → E → C2) (i₀ : Tip)
    (d₀ b : Bool) (i : ℕ) (y : Y) :=
  Reframe.record (R i) i₀ d₀ (quantity W₀ b i)
    (atTime (σ i) (δ i) y) (angle (θ i) (δ i) y) (H i y.2)

theorem Estimate.pull {R' : ℕ → ℝ} {H' : ℕ → E → C2} {d' : Bool} {A : ℕ → E → End} {B : End}
    (t : 0 < T) (h : Profile p z.2 A B) (v : Estimate W₀ T σ δ θ g₀ R H i₀ d₀ z)
    (u : ∀ b, ∀ᶠ y in joint p T z, raw W₀ σ δ θ R' H' i₀ d' b y.1 y.2 =
      assign (A y.1 y.2.2) (raw W₀ σ δ θ R H i₀ d₀ b y.1 y.2)) :
    Estimate W₀ T σ δ θ g₀ R' H' i₀ d' z :=
  fun b j => h.matrix (D:=fun i _ => factor b (δ i)*g₀ i) (b:=b)
    L.p.holder t (v b) (u b) j

end Ricci5.Rescaling
