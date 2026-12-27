import Ricci5.KummerFluxMeasurement
import Ricci5.KummerFluxWeight

/-! # The cap radius and the four-dimensional distance are controlled at every observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order)
open Parcel (Run amp)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
variable {J₀ : ℝ} {P : FiveManifold} {C : ℕ → ℝ}

theorem at_probe (Q : Probe a) :
    ∃ r, Encloses (project Q.x).1 r ∧ Real.sqrt r ≤ 2*ρ Q.x := by
  obtain ⟨b,q,d,k⟩ := Outside.closest Q.valid.regular
  refine ⟨_,?_,k⟩
  rcases le_or_gt (coreRadius^2) (flatNorm q) with u|u
  · exact .inl u
  obtain ⟨s,h⟩ := d.stem Q.valid.regular u
  refine .inr ⟨b,s,⟨encodeFlat s q,h.inside⟩,?_,(encode_pullbacks s h.lead_ne).1.le⟩
  rw [h.present,CapRead.actual b s h.inside]

theorem at_core (Q : Core a) :
    ∃ r, Encloses (spot (.inr Q)).1 r ∧ Real.sqrt r ≤ 12*Q.mass := by
  have j : ‖Q.p‖ ≤ 5 := Q.bound.trans (by norm_num)
  have k := CapLens.inner Q.positive Q.small.le j
  have a := Q.positive
  refine ⟨radiusSq (CapScale.dilate Q.mass Q.p),.inr
    ⟨Q.b,Q.d,⟨_,k⟩,?_,le_rfl⟩,?_⟩
  · rw [core_spot,CapRead.actual Q.b Q.d k]
  rw [CapScale.dilate_radius,Real.sqrt_le_iff]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left (CapLens.reach j) (sq_nonneg _)).trans ?_⟩
  nlinarith [sq_nonneg Q.mass]

def cost (L : Setup) := max ((1 + charge * 2) / Reading.shrink L) (1 + charge * 12)

theorem priced (q : RingAt a) (A : Site) (m : Good patch A (spot q)) :
    Covering.weight A.index (a.path (moment q) (spot q).2) (lateral (A.chart (spot q))) ≤
      cost L * Parcel.length q := by
  have k : Mark.Band (a.path (moment q) (spot q).2) := a.valid.ready.band _ _
  cases q with
  | inl Q =>
    obtain ⟨r,e,b⟩ := at_probe Q
    refine (e.weight k m).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (length_pos _).le)
    refine (add_le_add Q.valid.far (mul_le_mul_of_nonneg_left b charge_pos.le)).trans ?_
    change _ ≤ (1 + charge * 2) / Reading.shrink L * (Reading.shrink L * ρ Q.x)
    rw [←mul_assoc (_ / Reading.shrink L),div_mul_cancel₀ _ (Reading.shrink_pos _).ne']
    exact le_of_eq (by ring)
  | inr Q =>
    obtain ⟨r,e,b⟩ := at_core Q
    refine (e.weight k m).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (length_pos _).le)
    have h : Mark.scale (a.path (moment (.inr Q)) (spot (.inr Q)).2) = Q.mass := by
      rw [core_spot]
      rfl
    rw [h]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left b charge_pos.le) Q.mass).trans ?_
    change _ ≤ (1 + charge * 12) * Q.mass
    exact le_of_eq (by ring)

end Ricci5.Flux
