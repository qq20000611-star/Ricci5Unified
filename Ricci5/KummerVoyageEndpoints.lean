import Ricci5.KummerVoyageRead
import Ricci5.KummerVoyageFold

/-! # Exact transfer of terminal observations to a punctured model -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Voyage

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Kummer.Terminal Terminal.Mirror
open Outside (Above foot)
open BaseMetric (lateral height)
variable {x' : E} {U₀ : Tensor} {i₀ : Tip} {u v l B : ℝ}
namespace Touch
variable (k : Touch w σ g X δ r l)
include k

theorem evaluate :
    ∃ Z : ℕ → Y, ∃ z ∈ Puncture.domain (-l^2), Tendsto Z p (𝓝 z) ∧
      ∀ i j, |w.exterior j i (σ i,X i)| =
        |w.exterior j i (Outside.magnify L.z (duration L) (δ i) (Z i))| := by
  obtain ⟨t,h₁,a⟩ := k.timing
  obtain ⟨H,q,b,f,h₂⟩ := k.transverse
  obtain ⟨u,d⟩ := k.angle
  refine ⟨_,(t,flat (q,u)),⟨h₁,normal _ _ _ h₂⟩,
    a.prodMk_nhds (flat.continuous.continuousAt.tendsto.comp (b.prodMk_nhds d)),?_⟩
  intro i j
  obtain ⟨i₀,v⟩ := f i
  have q₀ := k.scale i
  have m : duration L + δ i ^ 2 * ((σ i - duration L) / δ i ^ 2) = σ i := by
    rw [mul_div_cancel₀ _ (sq_pos_of_pos q₀).ne',add_sub_cancel]
  change |component (w.U i) j _| =
    |component (w.U i) j (duration L+δ i^2*((σ i-duration L)/δ i^2),
      axisPt L.z + δ i • flat (H i,(fold (X i 0)-L.z)/δ i))|
  rw [m]
  symm
  refine observe (w.reply i).symmetric (k.pos i) v ?_ _ _
  rw [mul_div_cancel₀ _ q₀.ne',add_sub_cancel,cosine]

end Touch

end Ricci5.Voyage
