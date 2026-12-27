import Ricci5.KummerNeckWeight

/-! # Access to the exterior estimates at interior points and initial time -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Neck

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
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
variable {f : ∀ i, Focus (w.index i)}
namespace Stretch
variable (k : Stretch w σ δ f b T t)
include k

theorem point (m : z ∈ Pipe.inside b T) :
    Survey.Point w σ δ (coeff c δ f) (center f) z (2^(c+1)) := by
  have g := k.age.active (z:=z) m.1 m.2.1
  have t := g.mono (fun _ u => Ioo_subset_Icc_self u)
  have r : 0 < Outer.radius 0 z := by simpa only [Outer.radius,sub_zero] using m.2.2
  exact ⟨r,k.age.pos,g,k.distance z,k.clear r t,k.cost r t⟩

theorem access (r₀ : 0 < Outer.radius 0 z)
    (s₀ : ∀ᶠ i in p, atTime (σ i) (δ i) z ∈ Icc 0 (w.index i).T) :
    Exterior w.toArchive σ δ (coeff c δ f) (center f) z := by
  refine ⟨k.valid r₀ s₀,⟨(Outer.radius 0 z)⁻¹,?_⟩,⟨2^(c+1) / Outer.radius 0 z,?_⟩⟩
  · filter_upwards [k.distance z] with i h
    change δ i ≤ _ * ρ (Survey.coord σ δ (center f) z i).2
    rw [h,mul_comm (δ i),←mul_assoc,inv_mul_cancel₀ r₀.ne',one_mul]
  filter_upwards [k.cost r₀ s₀,k.valid r₀ s₀] with i q h
  rw [abs_mul,abs_of_pos (h.positive c)]
  exact (le_div_iff₀ r₀).mpr q

end Stretch

end Ricci5.Neck
