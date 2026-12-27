import Ricci5.KummerCylinderEnvelope
import Ricci5.KummerCylinderTransform

/-! # Common neighborhoods for finitely many uniform bounds -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

def cell (T : ℝ) (z : Y) (q : ℝ) := disk T z q⁻¹

theorem cell_mem (d : 0 < r) : cell T z r ∈ 𝓝[slab T] z := disk_nhds (inv_pos.mpr d)

theorem small_cell (a : D ∈ 𝓝[slab T] z) :
    ∀ᶠ r : ℝ in atTop, cell T z r ⊆ D := by
  obtain ⟨t,p,j⟩ := disk_subset a
  filter_upwards [tendsto_inv_atTop_zero.eventually (gt_mem_nhds p)] with r m
  exact fun _ h => j ⟨closedBall_subset_closedBall (le_of_lt m) h.1,h.2⟩

theorem joint_cell {P : I × Y → Prop} (e : ∀ᶠ v in joint l T z, P v) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ i in l, ∀ y ∈ cell T z r, P (i,y) := by
  obtain ⟨A,a,B,b,k⟩ := Filter.mem_prod_iff.mp e
  filter_upwards [small_cell b] with r u
  filter_upwards [a] with i c y j using k ⟨c,u j⟩

theorem Controlled.cell (a : Controlled l T α f z) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ i in l,
      Bdd (cell T z r) (f i) r ∧ Osc (cell T z r) (f i) α r := by
  obtain ⟨A,d,B,_,g⟩ := a
  filter_upwards [small_cell d,eventually_ge_atTop B] with r h j
  exact g.mono fun _ k => ⟨(k.1.restrict h).mono j,(k.2.restrict h).mono j⟩

theorem TimeControl.cell (a : TimeControl l T α f z) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ i in l,
      Bdd (cell T z r) (f i) r ∧ Tick (cell T z r) (f i) (1+α) r := by
  obtain ⟨A,d,B,_,g⟩ := a
  filter_upwards [small_cell d,eventually_ge_atTop B] with r h j
  exact g.mono fun _ k => ⟨(k.1.restrict h).mono j,(k.2.restrict h).mono j⟩

end Ricci5.Cylinder
