import Ricci5.KummerCapLimitTransition

/-! # Ancient homogeneous systems with compatible charts and radial control -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLimit

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack)
open AxialRate (velocity accel first)
open Reframe (lift)
variable {U : Bool → J → Field} {F : J → Field} {x : E} {z : Y} {p₁ q : C2}
    {t r s u T M : ℝ} {V : ALE.Spin} {j : J} {d : Bool}

open Kummer.Main Heart Microscope
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f : ∀ i, Focus (w.index i)}
    {i₀ : Tip} {b : Bool} {t₀ : ℝ}

structure Model (V : ALE.Spin) (T M : ℝ) (U : Bool → J → Field) : Prop where
  direction : V ∈ Mark.directions
  regular : ∀ ⦃z : Y⦄, z.1 < T → ∀ d j, Puncture.Regular (U d j) z
  equation : ∀ ⦃z : Y⦄, z.1 < T → ∀ d j, Horizon.eval (Heart.state V z) (U d) j z = 0
  compatible : Glued T U
  pos : 0 < M
  bounds : ∀ d, AxialRate.Decay T M (U d)

theorem models (k : Run w σ f V b T t₀) :
    ∃ M, ∀ i₀, Model V T M (ancient w σ f b i₀) := by
  obtain ⟨M,g,l⟩ := AxialRate.uniform k
  exact ⟨M,fun i₀ => ⟨k.direction,fun _ h => k.smooth h i₀,fun _ h => k.law h i₀,
    glued k i₀,g,l i₀⟩⟩

end Ricci5.CapLimit
