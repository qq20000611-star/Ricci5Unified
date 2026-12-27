import Ricci5.KummerNeckSeparation

/-! # Cost of the normalization between the two scales -/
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

variable (r₀ : 0 < Outer.radius 0 z)
  (s₀ : ∀ᶠ i in p, atTime (σ i) (δ i) z ∈ Icc 0 (w.index i).T)
include r₀ s₀

omit r₀ in
theorem reach_le : ∀ᶠ i in p, reach L (atTime (σ i) (δ i) z)
    (shiftAt (center f i) (δ i) z) ≤ 2*(f i).size := by
  obtain ⟨C,u,j⟩ := k.close z
  have a := k.slow.const_mul (2*C + Outer.radius 0 z)
  rw [mul_zero] at a
  filter_upwards [j,k.distance z,s₀,a.eventually (ge_mem_nhds zero_lt_one)] with i h d m b
  rw [←mul_div_assoc,div_le_iff₀ (f i).pos,one_mul] at b
  have g := enlarge_size _ _ (h m)
  change L.ρ (L.b+atTime (σ i) (δ i) z,(Survey.coord σ δ (center f) z i).2 0) +
    ρ (Survey.coord σ δ (center f) z i).2 ≤ _
  rw [axis,d]
  change (sample (f i) (σ i) (δ i) z m).size + _ ≤ _
  linarith

theorem cost : ∀ᶠ i in p, |coeff c δ f i| *
    Survey.price (L:=L) (c:=c) σ δ (center f) z i * Outer.radius 0 z ≤ 2^(c+1) := by
  filter_upwards [k.distance z,k.reach_le s₀,k.age.pos] with i h d a
  let y := Survey.coord σ δ (center f) z i
  have v : 0 < ρ y.2 := h.symm ▸ mul_pos a r₀
  have m := Real.rpow_le_rpow (reach_pos L y.1 v).le d e
  have g := (f i).pos
  rw [Real.mul_rpow (by norm_num) g.le] at m
  change |δ i/(f i).size^(c+1)| * (reach L y.1 y.2^(c+1)/ρ y.2) * _ ≤ _
  change ρ y.2 = _ at h
  rw [h,abs_of_pos (by positivity)]
  field_simp
  exact m.trans_eq (mul_comm _ _)

end Stretch

end Ricci5.Neck
