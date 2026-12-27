import Ricci5.KummerPondSupply

/-! # Uniform jet bounds and symmetry on the closed convex hull -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pond

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}

theorem act_cont (g : G) : Continuous (act g) := by
  apply continuous_pi
  intro p
  exact (response g p.2 (Site.base p.2)).continuous_of_finiteDimensional.comp
    (continuous_apply (p.1,travel g p.2))

theorem symm (h : U ∈ states L c l M) : ProductAtlas.Symmetric U := by
  intro g
  refine h {V | act g V = V} (isClosed_eq (act_cont g) continuous_id)
    ?_ (Eventually.of_forall fun _ _ w => w.2.1 g)
  intro X x Y y u v _ _ _
  change act g X = X at x
  change act g Y = Y at y
  change act g _ = _
  rw [map_add,map_smul,map_smul,x,y]

theorem expanded (h : U ∈ states L c l M) (q : a.l = l) : Expanded c a U M := by
  intro r j
  apply Reservoir.estimate h (read c r j) (read_cont _ _ _) Convey.window L.p.holder
  filter_upwards [Ioo_mem_nhdsLT a.bound] with T f V w
  exact w.2.2 a q f.1.le r j

theorem continuous {X : Type*} [TopologicalSpace X] {v : X → Tensor}
    (d : Continuous v) (h : ∀ x, v x ∈ states L c l M)
    (q : a.l = l) (r : RingAt a) (j : J) (m : z ∈ Zone) {w : Word} (e : degree w ≤ 2) :
    Continuous (fun x => tower 1 (read c r j (v x)) w z) :=
  Glass.continuous ((read_cont c r j).comp d) L.p.holder Convey.window m
    (fun x => expanded (h x) q r j) e

end Ricci5.Pond
