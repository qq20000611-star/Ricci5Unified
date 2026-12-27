import Ricci5.KummerSpokeUniform
import Ricci5.KummerBearingMatch

/-! # Convergence of the dimensionless phase and the rescaled radial cutoffs -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spoke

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
open Dial.Annulus (time place plane)
open BaseMetric (lateral)
open Reading (reach)
variable {F G : Focus a} {P : ∀ i, Probe (B i)} {Q : Probe a}
   {y : Y} {K h : ℝ} {q : C2} {X : ℕ → C2}

def scaled (Q : Probe a) (z : Y) : Stroke :=
  (envelope Q)⁻¹ • (Dial.readAt Q.focus Q.shift Q.radius z).dilate Q.radius

theorem related (Q : Probe a) (z : Y) :
    Magnify.Related Q.radius (Q.radius^2*small Q)
      (Rhythm.line L a.l a.H (time Q z) (place Q z 0)) (scaled Q z) := by
  rw [balance]
  exact Magnify.adjust _ _ (envelope_pos Q).ne'

theorem rescale (Q : Probe a) (z : Y) :
    scaled Q z = (item .v Q z,Q.radius • item .z Q z,
      Q.radius^2 • item .zz Q z,Q.radius^2 • item .t Q z) := by
  simp only [scaled,Dial.readAt,Rhythm.line,Rhythm.make,Stroke.dilate,Stroke.value,
    Stroke.slope,Stroke.bend,Stroke.speed,Prod.smul_mk,item,time,
    smul_comm (envelope Q)⁻¹ Q.radius,smul_comm (envelope Q)⁻¹ (Q.radius^2)]

theorem track (e : L.p.m = 1000) (m : z ∈ Convey.Zone)
    (l : Tendsto (fun i => (P i).radius) p (𝓝 r)) :
    ∃ w, Track p 1 L.p.α (fun i => scaled (P i)) z w := by
  obtain ⟨v,h⟩ := tracked e (u:=.v) (N:=0) (.inl ⟨rfl,rfl⟩) m p P
  obtain ⟨a,g⟩ := tracked e (u:=.z) (N:=1) (.inr (.inl ⟨rfl,rfl⟩)) m p P
  obtain ⟨b,j⟩ := tracked e (u:=.zz) (N:=2) (.inr (.inr ⟨.inr rfl,rfl⟩)) m p P
  obtain ⟨d,k⟩ := tracked e (u:=.t) (N:=2) (.inr (.inr ⟨.inl rfl,rfl⟩)) m p P
  have n := Tracking.const l 1 L.p.α z
  have u := Tracking.const (l.pow 2) 1 L.p.α z
  refine ⟨_,(h.prod ((n.smul g).prod ((u.smul j).prod (u.smul k)))).congr ?_ rfl⟩
  filter_upwards with v using (rescale _ _).symm

end Ricci5.Spoke
