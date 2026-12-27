import Ricci5.KummerConveyCrossing
import Ricci5.KummerConveyCore

/-! # Full jet control for every observation of a different admissible phase -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Convey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens Rescaling
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.Terminal Terminal.Mirror Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {B : ℕ → Stage L} {a : Stage L} {i : ℕ}
    {σ δ θ g : ℕ → ℝ} {X : ℕ → E} {z : Y} {t r : ℝ} {j : J} {U : Tensor}

namespace Pair
variable (k : Pair w B)
include k

theorem outer_good (Q : ∀ i, Probe (B i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (b : Bool) (j : J) : Good p 1 L.p.α z b (view w (fun i => .inl (Q i)) b j) := by
  by_cases u : Far w Q z
  · exact k.distant Q h d u b j
  obtain ⟨r,m⟩ := k.crossing Q h d u
  let σ := fun i => (Q i).shift
  let δ := fun i => (Q i).radius
  let X := fun i => (Q i).x
  let R := mass w.toArchive σ δ (fun i => X i 0) z
  obtain ⟨q₀,q,k,v⟩ := Horizon.axis_limit p X δ (fun i => (Q i).valid.regular)
    (fun i => (Q i).positive) (Eventually.of_forall fun i => (Q i).scale)
  obtain ⟨i₀,e⟩ := (Ultrafilter.eventually_exists_iff
    (P:=fun b i => Above (X i) b (δ i • q₀ i)) (f:=p)).mp (Eventually.of_forall v)
  have a := Horizon.Zone.distant (z:=z) (X:=X) (δ:=δ)
    (Eventually.of_forall fun i => (Q i).place d) m.timed.pos (Eventually.of_forall v) k
  let H := fun i y => (δ i/R i) • (q₀ i + lateral y)
  have g : Profile p z.2 H (r • (q+lateral z.2)) := by
    refine .mk (fun v : ℝ × C2 => fun y => v.1 • (v.2 + lateral y)) (m.scale.prodMk_nhds k) ?_
    unfold Function.uncurry lateral; fun_prop
  obtain ⟨d₀,l⟩ := choose_side (q:=r • (q+lateral z.2)) (by
    rw [Annular.flatNorm_scale]; exact mul_pos (sq_pos_of_pos m.positive) a)
  have s : ∀ᶠ y in joint p 1 z, Above (X y.1 + δ y.1 • y.2.2) i₀ (R y.1 • H y.1 y.2.2) := by
    filter_upwards [joint_fst.eventually e] with y f
    have u : 0 < R y.1 := positive w.toArchive σ δ _ z _
    have w := f.add (δ y.1 • y.2.2)
    rw [Horizon.displace] at w
    unfold H
    rw [smul_smul,mul_div_cancel₀ _ u.ne']
    exact w
  apply (incoming m g l s b j).congr
  filter_upwards with y
  rw [view,read_inl]
  exact mul_assoc _ _ _

theorem controls (A : ∀ i, RingAt (B i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (b : Bool) (j : J) : Good p 1 L.p.α z b (view w A b j) := by
  rcases Optics.alternatives p A with ⟨P,g⟩|⟨C,g⟩
  · apply (k.outer_good P h d b j).congr
    filter_upwards [joint_fst.eventually g] with y q
    rw [view,view,q]
  apply (k.core_good C h d b j).congr
  filter_upwards [joint_fst.eventually g] with y q
  rw [view,view,q]

end Pair

end Ricci5.Convey
