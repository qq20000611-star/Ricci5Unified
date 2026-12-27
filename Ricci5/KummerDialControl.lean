import Ricci5.KummerDialScale

/-! # Hölder control of all four normalized phase entries -/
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

def part (f : Focus a) (s r : ℝ) (u : Slot) (N : ℕ) (y : Y) : Spin :=
  fun j => f.charge N * sampleSlot f s r u j y

theorem track_slot (g : Grid p H σ δ T z) (m : z ∈ slab T) (e : HasOrder u N) :
    ∃ o, Track p T L.p.α (fun i => part (H i) (σ i) (δ i) u N) z o := by
  choose b h using fun j => Parcel.trace (g.differentiated e j) L.p.holder m
  exact ⟨b,Tracking.pi h⟩

theorem all (f : Focus a) (s r : ℝ) (z : Y) (h : atTime s r z ∈ Icc 0 a.T) :
    normalized f s r z =
    (phase f s r z,part f s r .z 1 z,part f s r .zz 2 z,part f s r .t 2 z) := by
  refine Prod.ext (value h f) (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    funext j
    simp only [normalized,readAt,Stroke.dilate,Stroke.slope,Stroke.bend,Stroke.speed,
      Rhythm.line,Rhythm.make,Prod.smul_mk,Pi.smul_apply,smul_eq_mul,part,Focus.charge,
      sampleSlot,MomentFlow.axis,Microscope.atPin]
    ring

theorem track (g : Grid p H σ δ T z) (m : z ∈ slab T) :
    ∃ v : Stroke, Mark.Band v.value ∧
      Track p T L.p.α (fun i => normalized (H i) (σ i) (δ i)) z v := by
  obtain ⟨o,k,t⟩ := Grid.select p H
  obtain ⟨a,h⟩ := track_slot g m (u:=.z) (N:=1) (.inl ⟨rfl,rfl⟩)
  obtain ⟨b,l⟩ := track_slot g m (u:=.zz) (N:=2) (.inr ⟨.inr rfl,rfl⟩)
  obtain ⟨d,j⟩ := track_slot g m (u:=.t) (N:=2) (.inr ⟨.inl rfl,rfl⟩)
  refine ⟨(o,a,b,d),Mark.allowed k,((g.track t).prod (h.prod (l.prod j))).congr ?_ rfl⟩
  filter_upwards [g.lands] with v s using (all _ _ _ _ s).symm

end Ricci5.Dial
