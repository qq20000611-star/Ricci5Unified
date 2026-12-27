import Ricci5.KummerAxialRateRing

/-! # Parabolic decay of the limiting tensor on the live interval -/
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

theorem limit (k : Run w σ f₀ V b T t) (m : z.1 ∈ timeSet b T)
    (s : ℝ) (j : J) (i₀ : Tip) (d₀ : Bool) :
    Tendsto (fun i => size s j (fun l => field w σ f₀ i₀ d₀ l i) z) p
      (𝓝 (size s j (solution w σ f₀ i₀ d₀) z)) := by
  have H := k.converges m i₀ d₀
  have C := (column s j).continuous
  exact ((C.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr
    (fun l => (H l).value))).abs.add ((C.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr
    (fun l => (H l).time))).abs.const_mul (s^2))).add
    ((C.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr
    (fun l => (H l).d2 0 0))).abs.const_mul (s^2))

theorem estimate (k : Run w σ f₀ V b T t) (m : z.1 ∈ timeSet b T)
    (y : Ring s q) (l : lateral z.2 = dilate s q)
    (B : ∀ᶠ i in p, Budget c (w.index i) (w.U i) M)
    (j : J) (i₀ : Tip) (d₀ : Bool) :
    s * size s j (solution w σ f₀ i₀ d₀) z ≤ 2^(c+1)*M := by
  apply le_of_tendsto ((limit k m s j i₀ d₀).const_mul s)
  have d := (((Heart.small w f₀).const_mul s).pow 2).const_mul 2
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)] at d
  have f := d.eventually_lt (tendsto_nhdsWithin_iff.mp w.time).1 (Outside.duration_pos L)
  filter_upwards [k.age.active m.1 m.2,ready k m i₀ d₀,conditions k m y,B,f] with i a r h g u
  obtain ⟨l₁,l₂⟩ := h (Ioo_subset_Icc_self a)
  exact control (f:=f₀ i) e y.pos g l a j i₀ d₀ r u.le l₁ l₂

end Ricci5.AxialRate
