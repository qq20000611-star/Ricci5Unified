import Ricci5.KummerSurveyTower

/-! # Radial weights for the first and second derivatives after rescaling -/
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
section
variable {u B : ℝ}

theorem radial {N : ℕ} (h : N ≤ 2) (q : 0 < u) (a : 0 < κ) (b : κ ≤ 1)
    (k : |d| * M * u ≤ B) (c : |(κ * (r * u))^N * s| ≤ M) :
    |d * r^N * s| ≤ (κ^2)⁻¹ * B * (u ^ (N+1))⁻¹ := by
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have v : κ^2 ≤ κ^N := pow_le_pow_of_le_one a.le b h
  calc
    _ ≤ |d * r^N * s| * u^(N+1) * κ^N :=
      mul_le_mul_of_nonneg_left v (by positivity)
    _ = |d| * |(κ * (r * u))^N * s| * u := by
      simp only [abs_mul,abs_pow,abs_of_pos a,abs_of_pos q,mul_pow,pow_succ]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (abs_nonneg d)) q.le).trans k

theorem charge (q : 0 < Outer.radius 0 z) (a : 0 < κ) (b : κ ≤ 1)
    (k : |d| * M * Outer.radius 0 z ≤ B)
    (m : ((zoom t r x).act z).1 ∈ Ioo 0 T)
    (g : Smooth T F ((zoom t r x).act z))
    (h : Charge T F ((zoom t r x).act z) M (κ * (r * Outer.radius 0 z))) :
    Puncture.Bounds (inspect d t r x F) z ((κ^2)⁻¹ * B) := by
  refine ⟨?_,fun i => ?_,fun i => ?_,?_⟩
  · simpa [inspect] using radial (r:=r) (s:=F ((zoom t r x).act z)) (Nat.zero_le 2) q a b k
      (by simpa using h.value)
  · rw [Lens.ds_zoom (g.space.differentiableAt (by simp))]
    simpa using radial (N:=1) (by decide) q a b k (r:=r)
      (s:=ds i F ((zoom t r x).act z)) (by simpa using h.first i)
  · rw [Lens.ds2_zoom g]
    exact radial (le_refl 2) q a b k (h.second i i)
  rw [tempo m g]
  exact radial (le_refl 2) q a b k h.time
end

end Ricci5.Survey
