import Ricci5.KummerSurveyPoint

/-! # Uniform interior control at a radial point -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Survey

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
variable {B : ℝ}
namespace Point
variable (a₀ : Point w σ δ g X z B)
include a₀

theorem valid :
    ∀ᶠ i in p, OuterPoint (w.index i) (coord σ δ X z i).1 (coord σ δ X z i).2 := by
  filter_upwards [a₀.scale,a₀.distance,a₀.interior,a₀.clear] with l h d q u
  have k : 0 < ρ (coord σ δ X z l).2 := d.symm ▸ mul_pos h a₀.radius
  refine ⟨k,Ioo_subset_Icc_self q,?_⟩
  change Mark.scale (axis w σ δ X z l) ≤ _
  linarith

theorem exterior : Exterior w.toArchive (fun i => origin (σ i) (δ i) z) δ g X (Puncture.mark z) := by
  have eq (l : ℕ) : atTime (origin (σ l) (δ l) z) (δ l) (Puncture.mark z) =
      (coord σ δ X z l).1 := congrArg Prod.fst (shift (σ l) (δ l) (X l) z)
  refine ⟨?_,⟨(Outer.radius 0 z)⁻¹,?_⟩,⟨B / Outer.radius 0 z,?_⟩⟩
  · filter_upwards [a₀.valid] with i h
    rw [eq]; exact h
  · filter_upwards [a₀.distance] with i h
    change δ i ≤ _ * ρ (coord σ δ X z i).2
    rw [h,mul_comm (δ i),←mul_assoc,inv_mul_cancel₀ a₀.radius.ne',one_mul]
  filter_upwards [a₀.cost,a₀.valid] with i q h
  rw [eq,abs_mul]
  change |g i| * |weight L c (coord σ δ X z i).1 (coord σ δ X z i).2| ≤ _
  rw [abs_of_pos (h.positive c)]
  exact (le_div_iff₀ a₀.radius).mpr q

end Point

end Ricci5.Survey
