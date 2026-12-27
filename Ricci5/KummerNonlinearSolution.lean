import Ricci5.KummerNonlinearExistence

/-! # The actual parameter choice with all basic solution estimates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Nonlinear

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
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Focus)
open Cascade (Universe force phase state)
open Outside (duration)
open AxialFamily (fits)
variable {e : 0 ≤ c+1} {δ : ℝ} {x₀ : Point}

structure Solution (L : Setup) (l : ℝ) where
  parameters : L.p = Kummer.Main.original
  location : L.z = Real.pi/2
  small : L.Small l
  prepared : Pond.Prepared L l
  safe : Rhythm.Safe L order l (Safety.budget l)
  data : Universe L order l (Safety.budget l)
  coupled : Coupled data

theorem branch (h : L.p = Kummer.Main.original) (v : L.z = Real.pi/2) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), Nonempty (Solution L l) := by
  have m : L.p.m = 1000 := by rw [h]; rfl
  have u : (L.p.m:ℝ)+1/2 ≤ order+1 := by rw [m]; norm_num [order]
  filter_upwards [solutions m,L.eventually_small,Pond.prepared L,
    Safety.safe u (by norm_num [order])] with l j d q a
  obtain ⟨k,b⟩ := j
  exact ⟨⟨h,v,d,q,a,k,b⟩⟩

theorem exists_branch :
    ∃ L : Setup, ∀ᶠ l in 𝓝[>] (0:ℝ), Nonempty (Solution L l) := by
  obtain ⟨L,p,z⟩ := Kummer.Main.chosen
  exact ⟨L,branch p z⟩

namespace Solution
variable (s₀ : Solution L l)
def U := state s₀.data
def X := phase s₀.data
def F := Rhythm.residual s₀.data

theorem mem : s₀.X ∈ L.ball l := Cascade.ball le_rfl s₀.data
theorem bound : s₀.U ∈ Pond.states L order l (Safety.budget l) := s₀.data.property.1
theorem equation : Cascade.Equation L l s₀.X s₀.U s₀.F := s₀.coupled.1
theorem valid : Canvas.Valid AxialFamily.patch (duration L) (Rhythm.path L l s₀.X) s₀.U :=
  Rhythm.valid s₀.prepared s₀.safe s₀.mem s₀.bound
theorem phase_equation :
    L.PhaseEquation l s₀.X s₀.X 0
      (L.completeForce (Cascade.project L l s₀.X s₀.U s₀.F)) := s₀.coupled.2

end Solution

end Ricci5.Nonlinear
