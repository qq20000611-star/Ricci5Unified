import Ricci5.KummerNonlinearPhysical

/-! # Simultaneous solution of the actual five-dimensional and period equations -/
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
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Focus)
open Cascade (Universe force phase state)
open Outside (duration)
open AxialFamily (fits)
variable {e : 0 ≤ c+1} {δ : ℝ} {x₀ : Point}

theorem admissible (e : 0 ≤ c+1) (k : L.p.m = 1000) (u : 2701 ≤ c) (d : c+1 ≤ 2996) :
    Cascade.Admissible L e Safety.budget (fun _ => Rhythm.residual) := by
  intro δ v
  obtain ⟨s,p,h⟩ := stages e k u d v
  refine ⟨s,Depot.constant L c,p,Depot.nn L c,?_⟩
  filter_upwards [Pond.prepared L,Safety.safe (L:=L) (c:=c)
    (by rw [k]; norm_num; linarith) (by linarith),Ioo_mem_nhdsGT p] with l a b m
  exact ⟨Rhythm.data a b,weighted h,cap_bound h a b m.1 m.2⟩

def order : ℝ := 2743+1/2

def Coupled (d : Universe L order l (Safety.budget l)) :=
  Cascade.Equation L l (phase d) (state d) (Rhythm.residual d) ∧
  L.PhaseEquation l (phase d) (phase d) 0 (L.completeForce (force Rhythm.residual d))

theorem solutions (k : L.p.m = 1000) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∃ d : Universe L order l (Safety.budget l), Coupled d :=
  Cascade.eventual (n:=2743) (c:=order) (by norm_num [order]) (by norm_num [order])
    (by filter_upwards [self_mem_nhdsWithin] with l h using Safety.pos h)
    (admissible (by norm_num [order]) k (by norm_num [order]) (by norm_num [order]))

end Ricci5.Nonlinear
