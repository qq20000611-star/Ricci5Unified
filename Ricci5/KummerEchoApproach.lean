import Ricci5.KummerEchoBolt

/-! # Change from the affine cap chart to an approaching flat chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral)
open Kummer.Terminal Terminal.Mirror
variable {X : ℕ → E} {H : ℕ → E → C2} {q : C2}

def rawExterior (w : GroupData (L:=L) e p n) (σ δ : ℕ → ℝ) (X : ℕ → E)
    (i : ℕ) (y : Y) :=
  live (component (feedback w i)) ((Lens.zoom (σ i) (δ i) (X i)).act y)

theorem arriving (m : Anchor w T σ δ (fun i => X i 0) g z r) (h : Profile p z.2 H q)
    (g₁ : lead d₀ q ≠ 0)
    (v : ∀ᶠ y in joint p T z, Above (X y.1 + δ y.1 • y.2.2) i₀
      (mass w σ δ (fun i => X i 0) z y.1 • H y.1 y.2.2))
    (j : J) : Decays p T L.p.α (fun i y => (δ i)^2*g i*rawExterior w σ δ X i y j) z := by
  let R := mass w σ δ (fun i => X i 0) z
  have f := Reframe.encode_smooth g₁
  have a := affine m (h.comp f) (R:=R) (s:=1) (by
    apply tendsto_const_nhds.congr'
    filter_upwards with i
    exact (div_self (positive w σ δ (fun i => X i 0) z i).ne').symm) one_pos i₀ d₀
  apply (h.derivative f).matrix (D:=fun i _ => (δ i)^2*g i)
    (V:=rawExterior w σ δ X)
    (U:=fun i y => Reframe.record (R i) i₀ d₀ (feedback w i) (atTime (σ i) (δ i) y)
      (angle (X i 0) (δ i) y) (encodeFlat d₀ (H i y.2)))
    (b:=true) L.p.holder m.pos a _ j
  filter_upwards [v,away h g₁ T,chart_entry (collapse w σ δ (fun i => X i 0) z) (h.comp f) T]
    with y s k d
  have u := positive w σ δ (fun i => X i 0) z y.1
  have t : flatNorm (R y.1 • H y.1 y.2.2) < coreRadius^2 := by
    rw [←(encode_pullbacks d₀ (Reframe.lead_ne u k)).1,Reframe.encode u,Reframe.size_eq]
    exact d
  exact Reframe.affine s u k t _ _

end Ricci5.Echo
