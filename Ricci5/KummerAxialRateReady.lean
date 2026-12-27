import Ricci5.KummerAxialRateSize

/-! # Regularity at a fixed interior time before passing to the limit -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {U : J → Field} {F : Field} {x : E} {z : Y} {r s t u v h : ℝ} {i : Ix} {j : J}
  {P : Fibre →L[ℝ] ℝ} {q : C2}

open Kummer.Main SpanGauge
open Microscope (sample Focus atTime angle)
open CapScale (dilate)
open Panel (Stage)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {A : Tensor}
    {f : Focus a} {i₀ : Tip} {d₀ : Bool}

open Upgrade Cylinder Heart
variable {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1} {T M t₀ : ℝ} {b : Bool}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f₀ : ∀ i, Focus (w.index i)}
    {V : ALE.Spin}

omit [FlatShape] in
theorem remove_window (d : Smooth 1 (Puncture.window z F) (Puncture.mark z)) :
    DifferentiableAt ℝ (fun u => F (u,z.2)) z.1 ∧
    ContDiffAt ℝ 2 (AtlasHeat.slice F z.1) z.2 := by
  have a := d.time.differentiableAt
    (Icc_mem_nhds (Puncture.marked z).1 (Puncture.marked z).2)
  have b := d.space
  change ContDiffAt ℝ 2 (AtlasHeat.slice F
    (Puncture.slide (Puncture.bias z) (Puncture.mark z)).1) z.2 at b
  rw [Puncture.middle] at b
  refine ⟨?_,b⟩
  have g : DifferentiableAt ℝ (fun u => Puncture.window z F (u,z.2)) (z.1-Puncture.bias z) := by
    rw [Puncture.bias,sub_sub_cancel]
    exact a
  simpa [Puncture.window,Puncture.slide,Function.comp_def] using
    g.comp z.1 (show DifferentiableAt ℝ (fun u => u-Puncture.bias z) z.1 from
      differentiableAt_id.sub_const _)

theorem ready (k : Run w σ f₀ V b T t) (m : z.1 ∈ timeSet b T)
    (i₀ : Tip) (d₀ : Bool) :
    ∀ᶠ i in p, Ready (fun j => field w σ f₀ i₀ d₀ j i) z := by
  have d (j : J) : ∀ᶠ i in p, Smooth 1 (Puncture.window z
      (field w σ f₀ i₀ d₀ j i)) (Puncture.mark z) := by
    have a := (Envelope.bound (k.control m i₀ d₀ j) L.p.holder).smooth
    obtain ⟨D,l,X,q,h⟩ := Filter.mem_prod_iff.mp a
    exact mem_of_superset l fun i s => h (a:=(i,Puncture.mark z))
      ⟨s,mem_of_mem_nhdsWithin (Puncture.in_slab z) q⟩
  filter_upwards [eventually_all.mpr d] with i u
  exact ⟨fun j => (remove_window (u j)).1,fun j => (remove_window (u j)).2⟩

end Ricci5.AxialRate
