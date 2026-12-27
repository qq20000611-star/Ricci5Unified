import Ricci5.KummerHorizonZoom

/-! # Cartesian formula for every derivative on a small lifted chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Outside (ρ Above component close)
open Upgrade Cylinder Tracking
open Lens (inspectAll)
variable {d : Bool} {b₀ : Tip} {s : Fits S} {m : E} {Z : Y}

omit [FlatShape] in
theorem displace (r : ℝ) (q : C2) (y : E) :
    r • q + lateral (r • y) = r • (q + lateral y) := by
  simp only [lateral,map_smul,Prod.smul_fst,smul_add]

def landscape (S : ℝ) (p : Spin × ℝ × C2) (x : E) :=
  plain (p.2.1^2/S) p.1 (p.2.2 + lateral x)

theorem zero_landscape (S r : ℝ) (q : C2) :
    landscape S (0,r,q) = fun _ => standard :=
  funext fun _ => plain_zero _ _

theorem landscape_smooth (S r : ℝ) (e : 0 < flatNorm (q+lateral x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (landscape S)) ((0,r,q),x) :=
  plain_smooth (A:=fun p : (Spin × ℝ × C2) × E => p.1.2.1^2/S) (D:=fun p => p.1.1)
    (Q:=fun p => p.1.2.2 + lateral p.2) e (by fun_prop) (by fun_prop)
    (by unfold lateral; fun_prop)

theorem far_packet (s : Fits S) (h : Mark.Band v) (e : 0 < r) (a : Above x b₀ (r • q))
    (k : 0 < ρ (x+r • z.2)) (g : 128 * Mark.scale v < flatNorm (r • (q+lateral z.2)))
    (l : flatNorm (r • (q+lateral z.2)) < coreRadius^2) (t : ℝ) :
    packet s v t r x z = pair (landscape S ((r^2)⁻¹ • v,r,q)) z.2 := by
  apply packet_of s h k
  have f : Continuous (fun y => flatNorm (r • (q+lateral y))) := by
    unfold flatNorm lateral; fun_prop
  have m : Continuous (fun y : E => ρ (x+r • y)) :=
    Outer.physical.radius.cont.comp (by fun_prop)
  filter_upwards [(f.tendsto z.2).eventually (Ioo_mem_nhds g l),
    (m.tendsto z.2).eventually (lt_mem_nhds k)] with y i j
  have p := a.add (r • y)
  rw [displace] at p
  obtain ⟨_,m⟩ := p.stem j i.2
  rw [m.metric s h]
  exact plain_surface h e i.1 _

theorem free_packet (s : Fits S) (h : Mark.Band v) (k : 0 < ρ (x+r • z.2))
    (g : (Outside.project (x+r • z.2)).1 ∈ Kummer.exterior S) (t : ℝ) :
    packet s v t r x z = frozen := by
  rw [←pair_const z.2]
  apply packet_of s h k
  have f : Continuous (fun y : E => x+r • y) := by fun_prop
  filter_upwards [(f.tendsto z.2).eventually ((regular_project k).fst.eventually
    ((Kummer.exterior_open S).eventually_mem g)),
    (f.tendsto z.2).eventually (Outer.physical.radius.cont.continuousAt.eventually (lt_mem_nhds k))]
    with y a b
  exact Outside.free b s h a _

end Ricci5.Horizon
