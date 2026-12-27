import Ricci5.KummerFluxMeasurement
import Ricci5.KummerCoveringCriterion

/-! # Matching the physical chart of the constructed solution to a late stage -/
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
open Nonlinear (Solution)
open Epoch (stop region line)
open Outside (duration)
variable {A₀ A₁ : Site} (s₀ : Solution L l)

theorem selected (m : z ∈ region L A₀) :
    ∃ a : Stage L, a.l = l ∧ a.H = s₀.X ∧ a.size ≤ 2*l ∧ z.1 + stop L ∈ Icc 0 a.T := by
  have d : max (z.1+stop L) (duration L-l^2) < duration L :=
    max_lt (Epoch.active m).2 (sub_lt_self _ (sq_pos_of_pos s₀.small.pos))
  obtain ⟨a,e,b,k⟩ := MomentFlow.selected s₀.prepared s₀.mem d
  obtain ⟨g,h⟩ := max_lt_iff.mp k
  have j : a.last ≤ l := Real.sqrt_le_iff.mpr ⟨s₀.small.pos.le,by linarith⟩
  refine ⟨a,e,b,?_,(Epoch.active m).1,g.le⟩
  rw [Panel.Stage.size,e]
  linarith

theorem invariant (g : t ∈ Ioo 0 (stop L)) (k : Good patch A₀ P) (h : Good patch A₁ P) :
    Fluid.energy (Weld.state s₀ A₀ (t,A₀.chart P)) =
      Fluid.energy (Weld.state s₀ A₁ (t,A₁.chart P)) := by
  have m : (t,A₀.chart P) ∈ region L A₀ := ⟨g,BaseMetric.domain_mem k⟩
  have n : (t,A₁.chart P) ∈ region L A₁ := ⟨g,BaseMetric.domain_mem h⟩
  exact Fluid.pulls (Weld.agree s₀ g k h).actual (Weld.reads s₀ n).actual
    (Weld.reads s₀ m).actual Canvas.frame Canvas.frame

theorem capture (g : t ∈ Ioo 0 (stop L)) (k : Good patch A₀ P)
    (e : a.l = l) (b : a.H = s₀.X) :
    Captured a s₀.U (t+stop L) P (Fluid.energy (Weld.state s₀ A₀ (t,A₀.chart P))) := by
  intro A h
  rw [invariant s₀ g k h,Weld.state,Epoch.input,realized
    (Epoch.ready s₀ (z:=(t,A.chart P)) (A:=A) ⟨g,BaseMetric.domain_mem h⟩).valid,e,b]
  rfl

theorem align (g : t ∈ Ioo 0 (stop L)) (k : Good patch A₀ P)
    (e : a.l = l) (b : a.H = s₀.X) (j : t+stop L ∈ Icc 0 a.T) :
    (line s₀ (t,A₀.chart P)).value = a.path (t+stop L) P.2 := by
  rw [Weld.signal s₀ g k,Rhythm.value,← MomentFlow.path (a:=a) j,e,b]

end Ricci5.Flux
