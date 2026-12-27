import Ricci5.KummerMeterScaling

/-! # From arbitrary sequences of readers to a uniform small bound -/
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

def Test (c : ℝ) (q : RingAt a) (F : Tensor) (M : ℝ) :=
  ∀ j, Bdd (region (Optics.chart c q).initial) (Optics.forcing c q F j) M ∧
    Osc (region (Optics.chart c q).initial) (Optics.forcing c q F j) L.p.α M

def TestAll (c : ℝ) (a : Stage L) (F : Tensor) (M : ℝ) :=
  ∀ q : RingAt a, Test c q F M

theorem Faint.bounds (d : Faint p B c η V₀) (A : ∀ i, RingAt (B i)) (v : 0 < M)
    (b : Bool) (j : J) :
    ∀ᶠ i in p, Bdd (region b) (Optics.forcing c (A i) ((η i)⁻¹ • V₀ i) j) M ∧
      Osc (region b) (Optics.forcing c (A i) ((η i)⁻¹ • V₀ i) j) L.p.α M :=
  compact L.p.holder.pos.le v (Weighted.compact b) (Weighted.sub b) fun _ m =>
    d.reader A ⟨Weighted.sub b m,Optics.within m⟩ j

theorem Faint.uniform (d : Faint p B c η V₀) (v : 0 < M) :
    ∀ᶠ i in p, TestAll c (B i) ((η i)⁻¹ • V₀ i) M := by
  unfold TestAll
  apply ultra_all
  intro A
  unfold Test
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_all.mpr (fun b => d.bounds A v b j)] with i h
  exact h _

theorem small (run : Parcel.Run L c p) (e : L.p.m = 1000) (k : c+1 ≤ 2996) :
    Faint p run.index c run.error run.force := fun A _ m => Spoke.decay run A e k m

theorem difference (run : Parcel.Run L c p) (e : L.p.m = 1000) (u : 1300 ≤ c) (k : c+1 ≤ 2996) :
    Faint p run.index (c+300) (fun i => Strong.allowance (run.index i).l) run.change :=
  fun A _ m => Strong.decay run A e u k m

end Ricci5.Meter
