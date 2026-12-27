import Ricci5.KummerFluxUniform
import Ricci5.KummerFluxSite

/-! # Pointwise weighted Ricci bound for the constructed five-dimensional flow -/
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

theorem actual (u : Uniform a) (g : t ∈ Ioo 0 (stop L)) (k : Good patch A₀ P)
    (e : a.l = l) (b : a.H = s₀.X) (j : t+stop L ∈ Icc 0 a.T) :
    Covering.factor s₀ A₀ (t,A₀.chart P) *
      Fluid.energy (Weld.state s₀ A₀ (t,A₀.chart P)) ≤ 1 := by
  obtain ⟨q,d,y⟩ := place a j P
  have f : Measured q s₀.U (Fluid.energy (Weld.state s₀ A₀ (t,A₀.chart P))) := by
    rw [Measured,d,y]
    exact capture s₀ g k e b
  have h := u s₀.U (by rw [e]; exact s₀.bound) q _ f A₀ (by rwa [y])
  rw [scaleAt,d,y,←align s₀ g k e b j] at h
  exact h

theorem solution (u : ∀ a : Stage L, a.l = l → a.size ≤ 2*l → Uniform a) :
    Covering.Energy s₀ 1 := by
  intro A z m
  obtain ⟨a,e,b,k,j⟩ := selected s₀ m
  have h := actual s₀ (u a e k) m.1 m.2.2 e b j
  rw [A.chart.right_inv m.2.1] at h
  exact h

theorem small (L : Setup) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ s₀ : Solution L l, Covering.Energy s₀ 1 := by
  by_cases h : L.p.m = 1000
  · filter_upwards [uniform h] with l u s₀ using solution s₀ u
  filter_upwards with l s₀
  exact (h (by rw [s₀.parameters]; rfl)).elim

theorem bound (L : Setup) :
    ∃ C > (0:ℝ), ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ s₀ : Solution L l, Covering.Energy s₀ C :=
  ⟨1,zero_lt_one,small L⟩

end Ricci5.Flux

