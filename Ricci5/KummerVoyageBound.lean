import Ricci5.KummerVoyageProbe

/-! # Extracting normalized amplitudes at or below the radial scale -/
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
namespace Path
variable (k : Path w σ g X)
include k

theorem ratio {d : ℕ → ℝ} (a : ∀ i, 0 < d i)
    (b : ∀ i, d i ≤ reach L (σ i) (X i)) :
    ∃ t, Tendsto (fun i => g i * ((d i)^(c+1) / rad X i)) p (𝓝 t) := by
  obtain ⟨M,h⟩ := k.cost
  refine ⟨_,ultra_bdd (M:=M) ?_⟩
  filter_upwards [h] with i v
  apply le_trans _ v
  have l := div_pos (Real.rpow_pos_of_pos (a i) (c+1)) (k.pos i)
  rw [abs_mul,abs_mul,abs_of_pos l,abs_of_pos (k.positive i)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (a i).le (b i) e) (k.pos i).le) (abs_nonneg _)

theorem gain (h : Tendsto (rad X) p (𝓝 r)) (d : 0 < r) : ∃ t, Tendsto g p (𝓝 t) := by
  obtain ⟨t,l⟩ := k.ratio k.pos (fun i => le_add_of_nonneg_left (k.slow i).le)
  refine ⟨_,(l.mul (h.div (h.rpow_const (Or.inl d.ne'))
    (Real.rpow_pos_of_pos d (c+1)).ne')).congr' ?_⟩
  filter_upwards with i
  have a := k.pos i
  have b := Real.rpow_pos_of_pos a (c+1)
  rw [Pi.div_apply]
  field_simp

theorem compact : ∃ r, 0 ≤ r ∧ Tendsto (rad X) p (𝓝 r) := by
  obtain ⟨r,l,h⟩ := ultra_compact (p:=p) (u:=rad X) (isCompact_Icc (a:=0) (b:=physical.R))
    (Eventually.of_forall fun i => ⟨(k.pos i).le,physical.dist_bound _⟩)
  exact ⟨r,l.1,h⟩

end Path

end Ricci5.Voyage
