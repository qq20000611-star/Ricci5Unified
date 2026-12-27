import Ricci5.KummerFluxDecay
import Ricci5.KummerFluxEnclose

/-! # A uniform Ricci bound on all late stages at once -/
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

def scaleAt (q : RingAt a) (A : Site) :=
  Covering.weight A.index (a.path (moment q) (spot q).2) (lateral (A.chart (spot q)))

def Uniform (a : Stage L) :=
  ∀ U ∈ Pond.states L order a.l (Safety.budget a.l),
    ∀ (q : RingAt a) (J₀ : ℝ), Measured q U J₀ →
      ∀ A : Site, Good patch A (spot q) → scaleAt q A * J₀ ≤ 1

theorem uniform (m : L.p.m = 1000) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ a : Stage L, a.l = l → a.size ≤ 2*l → Uniform a := by
  apply Safety.eventually_small
  intro p u g f
  unfold Uniform at f
  push Not at f
  choose B _e b V k q J h A d n using f
  have a : Tendsto (fun i => (B i).size) p (𝓝 0) := by
    have j := (g.mono_right nhdsWithin_le_nhds).const_mul 2
    rw [mul_zero] at j
    exact squeeze_zero (fun i => add_nonneg (B i).small.le (B i).positive.le) b j
  let w : Run L order p := ⟨by norm_num [order],by rw [m]; norm_num [order],B,V,a,k⟩
  have c₀ : Recorded w q J := Eventually.of_forall h
  have l₀ := upper m w q c₀ (K:=cost L) (u:=fun i => scaleAt (q i) (A i))
    (Eventually.of_forall fun i => ⟨(Covering.weight_pos ((B i).valid.ready.band _ _) _ _).le,
      priced _ _ (d i)⟩)
  obtain ⟨i,v⟩ := l₀.exists
  exact (n i).not_ge v

end Ricci5.Flux

