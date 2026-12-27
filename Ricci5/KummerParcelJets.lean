import Ricci5.KummerParcelFrame

/-! # Hölder control of the full jet, including the twice differentiated labels -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Parcel

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}

open Tracking
open Spatial (unit)
variable {T α : ℝ} {D : ℕ → J → Field}

omit [FlatShape] in
theorem tracked (h : ∀ j, JetBound p T α (fun i => D i j) z) (q : Fraction α) (m : z ∈ slab T) :
    ∃ b, Track p T α (fun i y => layer (D i) y) z b := by
  have e : ∀ᶠ v in joint p T z, ∀ j, Smooth T (D v.1 j) v.2 :=
    eventually_all.mpr (fun j => (h j).smooth)
  obtain ⟨b₀,a₀⟩ : ∃ b, Track p T α (fun i y => (layer (D i) y).val) z b := by
    simp only [layer_base]
    exact assemble (f:=fun i => live (D i)) (fun j => (h j).lower.value.drop q.pos q.lt.le) q m
  obtain ⟨b₁,a₁⟩ : ∃ b, Track p T α (fun i y => (layer (D i) y).d) z b := by
    apply linear (Spatial.standard 5)
    intro l
    obtain ⟨b,g⟩ := assemble (f:=fun i y j => ds l (D i j) y) (fun j => (h j).lower.first l) q m
    exact ⟨b,g.congr (e.mono fun _ s => (layer_d s l).symm) rfl⟩
  obtain ⟨b₂,a₂⟩ : ∃ b, Track p T α (fun i y => (layer (D i) y).dd) z b := by
    apply linear (Spatial.standard 5)
    intro l
    apply linear (Spatial.standard 5)
    intro k
    obtain ⟨b,g⟩ := assemble (f:=fun i y j => ds l (ds k (D i j)) y)
      (fun j => ((h j).partials k).first l) q m
    exact ⟨b,g.congr (e.mono fun _ s => (layer_dd s l k).symm) rfl⟩
  exact ⟨(b₀,b₁,b₂),a₀.prod (a₁.prod a₂)⟩

omit [FlatShape] in
theorem samples (h : ∀ j, JetBound p T α (fun i => D i j) z) (q : Fraction α) (m : z ∈ slab T) :
    ∃ b, Track p T α (fun i y => Canvas.sample (D i) y) z b := by
  obtain ⟨b,g⟩ := tracked h q m
  refine ⟨_,(g.comp Canvas.transform.contDiff.contDiffAt).congr ?_ rfl⟩
  exact (eventually_all.mpr (fun j => (h j).smooth)).mono fun _ e => Canvas.transform_eq e

end Ricci5.Parcel
