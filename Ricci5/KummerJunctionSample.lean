import Ricci5.KummerBoltPassVanish
import Ricci5.KummerVoyageStretch
import Ricci5.KummerReframeOutside

/-! # A criterion for vanishing after a bounded change of observed frames -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

def Interior (w : Batch (L:=L) e p n) (f : ∀ i, Focus (w.index i)) :=
  ∃ r > 0, ∀ᶠ i in p, r*(f i).mass^2 ≤ (f i).t ∧
    (f i).t + r*(f i).mass^2 ≤ (w.index i).T

theorem sample (h : Interior w f) (y : Tendsto Q p (𝓝 q)) (b : Tip) (d : Bool) :
    Tendsto (fun i => BoltSample.coeff c (f i) b (w.U i) d (Q i)) p (𝓝 0) := by
  obtain ⟨_,a,r⟩ := h
  obtain ⟨_,_,_,_,_,k⟩ := Heart.exists_run w f a r
  exact BoltPass.samples k y b d

omit [FlatShape] in
theorem move {ι : Type*} {l : Filter ι} {A : ι → ProductAtlas.End} {F : ι → Fibre}
    {h : ι → ℝ} {B : ProductAtlas.End}
    (a : Tendsto A l (𝓝 B)) (m : Tendsto F l (𝓝 0)) (y : Tendsto h l (𝓝 r)) :
    Tendsto (fun i => h i • assign (A i) (F i)) l (𝓝 0) := by
  have u : Continuous (fun w : ProductAtlas.End × Fibre => assign w.1 w.2) := by
    refine continuous_pi fun j => continuous_iff_continuousAt.mpr fun x => ?_
    exact (assign_smooth contDiffAt_fst contDiffAt_snd j).continuousAt
  have k := y.smul (u.continuousAt.tendsto.comp (a.prodMk_nhds m))
  simpa only [Function.comp_def,map_zero,smul_zero] using k

omit [FlatShape] in
theorem finite {A : Type*} [Finite A] (g : ℕ → A) : ∃ a, ∀ᶠ i in p, g i = a :=
  (Ultrafilter.eventually_exists_iff (f:=p) (P:=fun a i => g i = a)).mp
    (Eventually.of_forall fun _ => ⟨_,rfl⟩)

end Ricci5.Junction
