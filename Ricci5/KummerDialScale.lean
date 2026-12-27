import Ricci5.KummerParcelCriterion
import Ricci5.KummerMicroscopeFactors

/-! # The phase jet in coordinates based on the slow length scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Dial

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
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}

def readAt (f : Focus a) (s r : ℝ) (z : Y) :=
  Rhythm.line L a.l a.H (atTime s r z) (angle f.u r z)

def normalized (f : Focus a) (s r : ℝ) (z : Y) : Stroke :=
  (f.mass^2)⁻¹ • (readAt f s r z).dilate f.extent

omit [FlatShape] in
theorem normalize (k : 0 < t) (v : Stroke) (s r : ℝ) :
    (s • v.dilate t : Stroke).dilate (r/t) = s • v.dilate r := by
  simp only [Stroke.dilate,Stroke.value,Stroke.slope,Stroke.bend,Stroke.speed,
    Prod.smul_mk,smul_smul]
  rw [show r/t*(s*t)=s*r by field_simp,show (r/t)^2*(s*t^2)=s*r^2 by field_simp]

theorem related (f : Focus a) (s r R : ℝ) (z : Y) :
    Magnify.Related R (f.mass^2) (readAt f s r z) ((normalized f s r z).dilate (R/f.extent)) := by
  rw [normalized,normalize f.long]
  exact Magnify.adjust _ _ (sq_pos_of_pos f.positive).ne'

theorem read_value (m : atTime s r z ∈ Icc 0 a.T) (f : Focus a) :
    (readAt f s r z).value = actual f s r z := by
  exact (Microscope.sample f s r z m).eval.symm

theorem value (m : atTime s r z ∈ Icc 0 a.T) (f : Focus a) :
    (normalized f s r z).value = phase f s r z :=
  congrArg ((f.mass^2)⁻¹ • ·) (read_value m f)

end Ricci5.Dial
