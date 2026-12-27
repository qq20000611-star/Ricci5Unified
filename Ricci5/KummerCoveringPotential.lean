import Ricci5.KummerCoveringMaximum
import Ricci5.KummerCoveringDescent

/-! # A nonnegative scalar potential on the actual spacetime -/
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

variable (s₀ : Solution L l)

def selected (P : FiveManifold) := (BaseMetric.exists_good fits P).choose

theorem good (P : FiveManifold) : Good patch (selected P) P :=
  (BaseMetric.exists_good fits P).choose_spec

def potential (w : ℝ × FiveManifold) :=
  let a := selected w.2
  let b := Rhythm.path L l s₀.X (w.1+stop L) w.2.2
  localValue a.index (b.value,a.plane w.2.1)

theorem positive (w : ℝ × FiveManifold) : 0 ≤ potential s₀ w := nonneg _ _

theorem separate (v : Spin) (m : Good patch A P) (n : Good patch B P) :
    localValue A.index (v,A.plane P.1) = localValue B.index (v,B.plane P.1) := by
  let _ := A.avail
  let _ := B.avail
  obtain ⟨x,e⟩ := A.index.source_rep ((A.source P).mp m.1).1
  obtain ⟨y,f⟩ := B.index.source_rep ((B.source P).mp n.1).1
  have g : A.plane P.1 = x.val := by rw [←e]; exact A.index.chart_param x
  have j : B.plane P.1 = y.val := by rw [←f]; exact B.index.chart_param y
  rw [g,j]
  exact same v A.index B.index x y (e.trans f.symm) (e.symm ▸ m.2) (f.symm ▸ n.2)

def visible (A : Site) := localValue A.index ∘ Epoch.position s₀

theorem at_point (m : Good patch A P) (r : t ∈ Ioo 0 (stop L)) :
    potential s₀ (t,P) = visible s₀ A (t,A.chart P) := by
  simp only [visible,Function.comp_apply,Epoch.position,Weld.signal s₀ r m,BaseMetric.lateral_at]
  exact separate _ (good P) m

theorem realize (m : z ∈ region L A) :
    (Weld.place s₀ A).localField (potential s₀) z = visible s₀ A z := by
  have h := at_point s₀ (P:=A.chart.symm z.2) (A:=A) (t:=z.1) m.2.2 m.1
  rw [A.chart.right_inv m.2.1] at h
  exact h

theorem germ (m : z ∈ region L A) :
    (Weld.place s₀ A).localField (potential s₀) =ᶠ[𝓝 z] visible s₀ A :=
  ((Epoch.interior L A).openSet.eventually_mem m).mono fun _ d => realize s₀ d

theorem regular (m : z ∈ region L A) :
    AtlasHeat.Second (stop L) L.p.α (visible s₀ A) z := by
  have h := local_smooth A.index (Epoch.band s₀ m) (lateral z.2)
  exact Epoch.regular s₀ m (h.comp (Epoch.bundle s₀ A z) (f:=Prod.fst) contDiffAt_fst)

theorem prior (m : z ∈ region L A) :
    Channel.prior (stop L) L.p.α ((Weld.place s₀ A).localField (potential s₀)) z :=
  ((Epoch.interior L A).openSet.eventually_mem m).mono fun _ d =>
    (regular s₀ d).congr (germ s₀ d).symm

end Ricci5.Covering
