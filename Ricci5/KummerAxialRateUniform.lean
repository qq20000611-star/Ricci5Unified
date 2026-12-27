import Ricci5.KummerAxialRatePast

/-! # Uniform spatial decay and two additional powers for the parabolic derivatives -/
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

def Decay (T M : ℝ) (U : J → Field) : Prop :=
  ∀ ⦃z : Y⦄, z.1 < T → ∀ ⦃s q⦄, Ring s q → lateral z.2 = dilate s q →
    ∀ j, s * size s j U z ≤ M

theorem ancient_decay (k : Run w σ f₀ V b T t)
    (a : 0 < M) (B : ∀ᶠ i in p, Budget c (w.index i) (w.U i) M)
    (i₀ : Tip) (d₀ : Bool) : Decay T (2^(c+1)*M) (ancient w σ f₀ b i₀ d₀) := by
  intro z l s q y d j
  cases b
  · exact estimate k ⟨l,by simp⟩ y d B j i₀ d₀
  rcases lt_trichotomy z.1 0 with m|m|m
  · rw [show ancient w σ f₀ true i₀ d₀ = fun i => past (solution w σ f₀ i₀ d₀ i)
      from rfl,past_out m,mul_zero]
    positivity
  · rw [show z = (0,z.2) from Prod.ext m rfl,past_start k,mul_zero]
    positivity
  rw [show ancient w σ f₀ true i₀ d₀ = fun i => past (solution w σ f₀ i₀ d₀ i)
      from rfl,past_pos m]
  exact estimate k ⟨l,fun _ => m⟩ y d B j i₀ d₀

theorem uniform (k : Run w σ f₀ V b T t) :
    ∃ M > 0, ∀ i₀ d₀, Decay T M (ancient w σ f₀ b i₀ d₀) := by
  obtain ⟨M,a,B⟩ := SpanGauge.uniform w
  exact ⟨_,mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (c+1)) a,
    ancient_decay k a B⟩

end Ricci5.AxialRate
