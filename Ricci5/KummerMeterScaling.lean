import Ricci5.KummerMeterCompact
import Ricci5.KummerStrongDifference

/-! # The source normalization and the fixed change of radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meter

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}

variable {V₀ : ℕ → Tensor} {η : ℕ → ℝ} {e : 0 ≤ c+1}
open Weighted (region)

def Faint (p : Ultrafilter ℕ) (B : ℕ → Stage L) (c : ℝ) (η : ℕ → ℝ) (V₀ : ℕ → Tensor) :=
  ∀ A : ∀ i, RingAt (B i), ∀ z ∈ Convey.Zone, ∀ j,
    Decays p 1 L.p.α (fun i y => (η i / Parcel.gain c (A i))⁻¹ *
      Parcel.load (A i) (V₀ i) y j) z

theorem value (Q : RingAt a) (c w : ℝ) (V : Tensor) (z : Y) (j : J) :
    Optics.forcing c Q (w⁻¹ • V) j z =
      (Parcel.ratio Q ^ 2)⁻¹ * ((w / Parcel.gain c Q)⁻¹ * Parcel.load Q V z j) := by
  have m : 0 < Parcel.ratio Q := by
    cases Q with
    | inl _ => exact one_pos
    | inr _ => exact inv_pos.mpr (Reading.shrink_pos L)
  rw [Optics.forcing,map_smul,Pi.smul_apply,Parcel.view]
  change Optics.radius Q ^ 2 * (w⁻¹ * (Parcel.gain c Q *
    Parcel.raw Q V j ((Parcel.path Q).act z))) = (Parcel.ratio Q ^ 2)⁻¹ *
      ((w / Parcel.gain c Q)⁻¹ * (Parcel.length Q ^ 2 * Parcel.raw Q V j ((Parcel.path Q).act z)))
  rw [← Parcel.scaled,inv_div,div_eq_mul_inv]
  field_simp

theorem Faint.reader (d : Faint p B c η V₀) (A : ∀ i, RingAt (B i))
    (m : z ∈ Convey.Zone) (j : J) :
    Decays p 1 L.p.α (fun i => Optics.forcing c (A i) ((η i)⁻¹ • V₀ i) j) z := by
  have h : ∃ r, ∀ᶠ i in p, Parcel.ratio (A i) = r := by
    rcases Optics.alternatives p A with ⟨P,g⟩|⟨Q,g⟩
    · refine ⟨1,?_⟩
      filter_upwards [g] with i a
      rw [←a]; rfl
    refine ⟨(Reading.shrink L)⁻¹,?_⟩
    filter_upwards [g] with i a
    rw [←a]; rfl
  obtain ⟨r,u⟩ := h
  apply ((d A z m j).mul (Controlled.const (r^2)⁻¹)).congr
  filter_upwards [joint_fst.eventually u] with y h₀
  rw [value,h₀]

end Ricci5.Meter
