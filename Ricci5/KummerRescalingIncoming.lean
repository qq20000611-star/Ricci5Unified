import Ricci5.KummerRescalingCrossing

/-! # Pull a moving exterior sequence back to its normalized cap profile -/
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

omit [FlatShape] in
theorem choose_side (g : 0 < flatNorm q) : ∃ d, lead d q ≠ 0 := by
  by_cases h : q.1 = 0
  · refine ⟨true,?_⟩
    change q.2 ≠ 0
    intro j
    simp [flatNorm,h,j] at g
  exact ⟨false,h⟩

omit [FlatShape] in
theorem away (h : Profile p z.2 H q) (g : lead d₀ q ≠ 0) (T : ℝ) :
    ∀ᶠ y in joint p T z, lead d₀ (H y.1 y.2.2) ≠ 0 := by
  have k : Continuous (lead d₀) := by cases d₀ <;> first | exact continuous_fst | exact continuous_snd
  exact (h.jointly T).eventually (k.continuousAt.eventually_ne g)

def rawExterior (W₀ : GroupData (L:=L) e p n) (σ δ : ℕ → ℝ) (X : ℕ → E)
    (b : Bool) (i : ℕ) (y : Y) :=
  live (component (quantity W₀ b i)) ((Lens.zoom (σ i) (δ i) (X i)).act y)

theorem incoming (m : Anchor W₀ T σ δ (fun i => X i 0) g₀ z r) (h : Profile p z.2 H q)
    (g : lead d₀ q ≠ 0)
    (v : ∀ᶠ y in joint p T z, Above (X y.1 + δ y.1 • y.2.2) i₀
      (mass W₀ σ δ (fun i => X i 0) z y.1 • H y.1 y.2.2))
    (b : Bool) (j : J) : Good p T L.p.α z b (Optics.window W₀ σ δ g₀ X b j) := by
  let R := mass W₀ σ δ (fun i => X i 0) z
  have f := Reframe.encode_smooth g
  have a := m.all (h.comp f) i₀ d₀
  apply (h.derivative f).matrix (D:=fun i _ => factor b (δ i)*g₀ i)
    (V:=rawExterior W₀ σ δ X b)
    (U:=raw W₀ σ δ (fun i => X i 0) R (fun i y => encodeFlat d₀ (H i y)) i₀ d₀ b)
    L.p.holder m.pos (a b) _ j
  filter_upwards [v,away h g T,chart_entry (collapse W₀ σ δ (fun i => X i 0) z) (h.comp f) T]
    with y s k d
  have u := positive W₀ σ δ (fun i => X i 0) z y.1
  have t : flatNorm (R y.1 • H y.1 y.2.2) < coreRadius^2 := by
    rw [←(encode_pullbacks d₀ (Reframe.lead_ne u k)).1,Reframe.encode u,Reframe.size_eq]
    exact d
  exact Reframe.affine s u k t _ _

end Ricci5.Rescaling
