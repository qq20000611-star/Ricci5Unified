import Ricci5.KummerOrbitMixedLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instMixedOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c : JetConstants} {k : ℕ}

theorem mixed_seed (src : SourceOrderMass c (k+1)) :
    ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C : ℝ, 0 ≤ C ∧ ∀ i : MixedIndex c (k+1),
      (∫ x in closedBall (0:C2) r, ‖i.Y x‖^2 ∂windowHaar) ≤ C * i.δ^2 := by
  obtain ⟨H,hp,bd⟩ := src
  obtain ⟨G,gp,seed⟩ := scale_field_seed c.mp c.D c.tp
  intro r hr
  refine ⟨G*H,by positivity,?_⟩
  intro i
  obtain ⟨g,dom,gi,gm⟩ := bd i.a i.l i.hs i.len
  have pt := i.a.point
  have reg := i.a.region
  rw [←i.h.em,←i.h.ea] at pt
  rw [←i.h.em] at reg
  exact seed i.b i.h.small i.h.wide i.a.data i.a.pick (i.a.act i.h) r hr i.a.big
    i.h.em i.h.ea (i.a.X i.l) ((i.a.law i.l i.ne).approx i.a.u i.a.hu)
    (fun x hx => (i.a.reg i.l i.h x hx).continuousAt.continuousWithinAt)
    i.h.er pt i.a.rp c.kp c.hd reg i.a.small i.a.tiny g gi dom H (by rw [i.h.er];exact gm)

theorem mixed_interior (src : SourceOrderMass c (k+1)) (sp : SpatialOrder c k) :
    ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n,
      WeightedInterior (MixedIndex.δ (c:=c) (k:=k+1)) MixedIndex.Y r n :=
  c.linear MixedIndex.patch MixedIndex.Y MixedIndex.δ (fun i => i.b.weight_pos)
    (fun i => i.a.closed i.l i.ne i.h) (mixed_seed src) (mixed_local_source sp)

theorem next_spatial (sp : SpatialOrder c k) (src : SourceOrderMass c (k+1)) :
    SpatialOrder c (k+1) := by
  intro r hr n
  obtain ⟨B,bp,bd⟩ := sp r hr n
  obtain ⟨L,lp,cap⟩ := weighted_list_bound (X:=MixedIndex.Y)
    (fun i => i.a.reg i.l i.h) (mixed_interior src sp) hr n
  refine ⟨max B L,le_max_of_le_left bp,?_⟩
  intro a b h l hs len x hx
  rcases Nat.lt_or_eq_of_le len with lt|eq
  · exact (bd a b h l hs (by omega) x hx).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) b.weight_pos.le)
  let i : MixedIndex c (k+1) := ⟨a,b,h,l,hs,eq⟩
  exact ⟨a.reg l h x (closedBall_subset_ball hr.2 hx),fun t ht hl =>
    (cap i t ht hl x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) b.weight_pos.le)⟩

theorem mixed_orders (c : JetConstants) (k : ℕ) : EnergyOrder c k ∧ SpatialOrder c k := by
  induction k with
  | zero => exact ⟨initial_energy c,initial_spatial c⟩
  | succ k ih =>
    have src := mixed_source_mass ih.1 ih.2
    exact ⟨next_energy ih.1 src,next_spatial ih.2 src⟩

theorem mixed_constants (c : JetConstants) (k : ℕ) :
    ∃ L : ℕ → ℝ, (∀ n, 0 ≤ L n) ∧ ∀ i : MixedIndex c k,
      WeightedSpatialOrders i.Y L i.b.a i.b.y := by
  apply interior_constants (fun i : MixedIndex c k => i.b.a) (fun i => i.b.y) MixedIndex.Y
  have hr : (1/4:ℝ) ∈ Ioo (0:ℝ) (1/2) := by constructor <;> norm_num
  cases k with
  | zero =>
    intro n
    obtain ⟨B,bp,bd⟩ := c.base _ hr n
    refine ⟨B,bp,?_⟩
    intro i
    unfold MixedIndex.Y
    rw [List.length_eq_zero_iff.mp i.len]
    exact bd i.patch
  | succ k =>
    obtain ⟨en,sp⟩ := mixed_orders c k
    exact mixed_interior (mixed_source_mass en sp) sp _ hr

end Ricci5.Kummer.Forms.IndependentMarking
