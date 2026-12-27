import Ricci5.KummerCoveringPotential

/-! # Computing the scalar cost from the moving geometric data -/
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

open Canvas (Room frame)
open AtlasHeat (Second)
open Channel (Law)

def cost (G : Weld.State) (d : Balance.Data Room ℝ) :=
  d.t - frame.trace G.B d.dd - d.d G.speed

omit [FlatShape] in
theorem physical {a : Law} {G : Weld.State} {D : Y → Balance.Data Room ℝ}
    {F : Field} {T α : ℝ} (m : G.Reads a z)
    (h : ∀ᶠ y in 𝓝 z, Render.Material frame D y)
    (e : ∀ᶠ y in 𝓝 z, F y = (D y).x) (r : z.1 ∈ Ioo 0 T)
    (s : Second T α F z) : a.act T F z = cost G (D z) := by
  have k := Render.Material.code_eq (Q:=Bochner.chartOp a.m)
    h (ContinuousLinearMap.id ℝ ℝ) e r s m.actual m.matrix
  rw [Channel.Law.act,←HeatJet.code_op,←k]
  change _ - _ = _ - _ - _
  congr 1
  conv_rhs => rw [←frame.expand G.speed]
  have q (i : Ix) := congrFun m.vector i
  have d (i : Ix) : AtlasHeat.ds i F z = (D z).d (frame.e i) :=
    h.self_of_nhds.first (ContinuousLinearMap.id ℝ ℝ) e
      (s.value.near.self_of_nhdsWithin (show z ∈ slab T from Ioo_subset_Icc_self r)) i
  simp only [Compensate.advect,map_sum,map_smul,smul_eq_mul,d,q,Balance.components]

variable (s₀ : Solution L l)

def bill (A : Site) (z : Y) := cost (Weld.state s₀ A z)
  (Pencil.data (localValue A.index) (line s₀ z) (lateral z.2))

theorem charged (m : w ∈ (Weld.place s₀ A).map.source) :
    (Weld.place s₀ A).atCost (potential s₀) (stop L) w =
      bill s₀ A ((Weld.place s₀ A).map w) := by
  have n : (Weld.place s₀ A).map w ∈ region L A := (Weld.place s₀ A).map.map_source m
  rw [Channel.Patch.atCost, Channel.act_congr _ (show (Weld.place s₀ A).map w ∈ slab (stop L)
    from Ioo_subset_Icc_self n.1) (germ s₀ n)]
  exact physical (D:=Epoch.evaluate s₀ (localValue A.index)) (Weld.reads s₀ n)
    (((Epoch.interior L A).openSet.eventually_mem n).mono fun _ j => Epoch.material s₀ j
       fun y h => local_smooth _ (Epoch.band s₀ h) (lateral y.2))
    (Eventually.of_forall fun _ => rfl) n.1 (regular s₀ n)

end Ricci5.Covering
