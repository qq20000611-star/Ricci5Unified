import Ricci5.KummerAxialRateReady

/-! # Transferring a finite budget to the rescaled parabolic jet -/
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

theorem lower {g : Focus a} (d : 0 ≤ c+1) (l : 0 < s) (a₀ : g.size ≤ 2*f.size) :
    s ≤ 2^(c+1) * (price c g (s*f.mass) / price c f f.mass) := by
  have u := Real.rpow_le_rpow g.pos.le a₀ d
  rw [Real.mul_rpow (by norm_num) f.pos.le] at u
  have a := f.positive
  have b := f.pos
  have j := g.pos
  unfold price
  field_simp
  exact u

theorem control (e : 0 ≤ c+1) (l : 0 < s) (y : Budget c a A M)
    (h : lateral z.2 = dilate s q) (m : atTime t f.mass z ∈ Ioo 0 a.T)
    (j : J) (i₀ : Tip) (d₀ : Bool)
    (k : Ready (Heart.view (price c f f.mass) t f.mass f.u i₀ d₀ A) z)
    (fit : 2*(s*f.mass)^2 ≤ a.T)
    (r₀ : SpanGauge.Range (sample f t f.mass z (Ioo_subset_Icc_self m)) (s*f.mass) q)
    (d : (sample f t f.mass z (Ioo_subset_Icc_self m)).size ≤ 2*f.size) :
    s * size s j (Heart.view (price c f f.mass) t f.mass f.u i₀ d₀ A) z ≤ 2^(c+1)*M := by
  let g := sample f t f.mass z (Ioo_subset_Icc_self m)
  have b : Reading.Admits a.T (s*f.mass) g.t := ⟨mul_pos l f.positive,fit,g.time⟩
  have u := y g _ q r₀ i₀ d₀ j
  have a₀ := div_pos (positive g c b.pos) (positive f c f.positive)
  rw [amount,compare c A j i₀ d₀ l h (Ioo_subset_Icc_self m),equal a₀.le s j k
    (interior b m)] at u
  apply le_trans (mul_le_mul_of_nonneg_right (lower e l d) nonneg)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left u (by positivity)

end Ricci5.AxialRate
