import Ricci5.KummerDepotAnchor

/-! # Physical cap cylinders lie in the normalized compact region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Depot

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos)
variable {A : Stage L} {F G : Focus A}
    {B : ℕ → Stage L} {H : ∀ i, Focus (B i)} {s : ℝ}

variable {u₀ u₁ : Point} {M K : ℝ}
open Weighted (region)

def mapPoint (F : Focus A) (z : Y) : Point :=
  (L.b + atTime (start F) (radius F) z, angle F.u (radius F) z)

def coordinates (F : Focus A) (u : Point) : Y :=
  ((u.1-L.b-start F)/radius F^2, ((u.2-F.u)/radius F) • AxisHeat.e 0)

theorem recovers (F : Focus A) (u₀ : Point) : mapPoint F (coordinates F u₀) = u₀ := by
  have k := pos F
  ext
  · simp only [mapPoint,atTime,coordinates]
    field_simp
    ring
  simp only [mapPoint,Microscope.angle,coordinates,PiLp.smul_apply,smul_eq_mul]
  simp [AxisHeat.e]
  field_simp
  ring

theorem contains (a : Admits A.T (radius F) F.t) (h : u₀ ∈ cyl L.slab F.pin F.mass) :
    coordinates F u₀ ∈ region true := by
  have d := pos F
  have j : L.b ≤ u₀.1 := h.1.1
  have g : 0 ≤ L.b+F.t-u₀.1 ∧ L.b+F.t-u₀.1 ≤ F.mass^2 := h.2.2
  have u : 0 ≤ u₀.1-L.b-start F := by
    unfold start Reading.start
    apply sub_nonneg.mpr
    refine max_le (sub_nonneg.mpr j) ((min_le_right _ _).trans ?_)
    unfold radius
    nlinarith [g.2]
  constructor
  · change (u₀.1-L.b-start F)/radius F^2 ∈ Icc 0 1
    exact ⟨div_nonneg u (sq_nonneg _),(div_le_iff₀ (sq_pos_of_pos d)).mpr
      (by unfold start; linarith [g.1,a.right])⟩
  rw [mem_closedBall_zero_iff]
  simp only [coordinates,norm_smul,AxisHeat.e,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,
    Real.norm_eq_abs,abs_div,abs_of_pos d]
  rw [div_le_iff₀ d]
  have l : |u₀.2-F.u| < F.mass := h.2.1
  unfold radius
  linarith [F.positive]

end Ricci5.Depot
