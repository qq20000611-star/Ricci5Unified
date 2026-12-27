import Ricci5.KummerCoveringWeight
import Ricci5.KummerFluidEnergy
import Ricci5.KummerWeldAtlas
import Ricci5.KummerChannelPotential

/-! # Uniform local hypotheses for the scalar curvature estimate -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.CapMetric (fibreSquare)
open ALE (Spin)
open AxialFamily (patch fits)
open BaseMetric (height lateral Good)
open Nonlinear (Solution)
open Epoch (region stop line)
variable [FlatShape] {A B : Site} {L : Kummer.Main.Setup} {l t C K c : ℝ}
    {z : Y} {w : ℝ × FiveManifold} {P : FiveManifold} {v : Spin} {x y : C2}

def factor (s₀ : Solution L l) (A : Site) (z : Y) :=
  weight A.index (line s₀ z).value (lateral z.2)

theorem factor_pos (s₀ : Solution L l) (d : z ∈ region L A) :
    0 < factor s₀ A z := weight_pos (Epoch.band s₀ d) _ _

def Energy (s₀ : Solution L l) (C : ℝ) : Prop :=
  ∀ A : Site, ∀ z ∈ region L A, factor s₀ A z * Fluid.energy (Weld.state s₀ A z) ≤ C

def Identified (s₀ : Solution L l) : Prop :=
  ∀ (A : Site) (w : ℝ × FiveManifold) (_ : w ∈ (Weld.place s₀ A).map.source)
    (e : (Weld.place s₀ A).Chart (stop L) L.p.α), (Weld.place s₀ A).map w ∈ e.S →
    (Weld.place s₀ A).curved e w = Fluid.energy (Weld.state s₀ A ((Weld.place s₀ A).map w))

structure Estimate (s₀ : Solution L l) (H : ℝ × FiveManifold → ℝ) (c K : ℝ) : Prop where
  pos : 0 < c
  nonneg : ∀ w : ℝ × FiveManifold, w.1 ∈ Ioo 0 (stop L) → 0 ≤ H w
  chart : ∀ w : ℝ × FiveManifold, w.1 ∈ Ioo 0 (stop L) → ∃ A : Site,
    w ∈ (Weld.place s₀ A).map.source ∧
    Channel.prior (stop L) L.p.α ((Weld.place s₀ A).localField H) ((Weld.place s₀ A).map w) ∧
    (Weld.place s₀ A).atCost H (stop L) w ≤ K-c/factor s₀ A ((Weld.place s₀ A).map w)

end Ricci5.Covering
