import Ricci5.KummerOrbitMixedScaleData

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 320000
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
local instance instMixedEnergyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {c : JetConstants} {k : ℕ}

theorem initial_energy (c : JetConstants) : EnergyOrder c 0 := by
  obtain ⟨G,gp,ctrl⟩ := ScaleSelection.control c.mp c.D
  refine ⟨G*c.H,mul_nonneg gp.le c.hp,?_⟩
  intro a l _ len
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
  let f := (a.M a.u).variationDensity (correctionOrbit a.T a.u)
  refine ⟨fun y => G*f y,ctrl a.cover (u:=a.u) (fun _ h => h.em)
    (correctionOrbit a.T a.u) (a.data.row a.u a.big a.u a.big),a.initial.1.const_mul G,?_⟩
  have e : (fun y => a.weight y * (G*f y)) = fun y => G*(a.weight y*f y) :=
    funext fun y => mul_left_comm _ _ _
  rw [e,integral_const_mul,mul_assoc G c.H]
  exact mul_le_mul_of_nonneg_left a.initial.2 gp.le

theorem initial_spatial (c : JetConstants) : SpatialOrder c 0 := by
  intro r hr n
  obtain ⟨B,bp,bd⟩ := weighted_list_bound (X:=ScalePatch.X) (fun z => z.reg) c.base hr n
  refine ⟨B,bp,?_⟩
  intro a b h l _ len x hx
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
  exact ⟨h.reg x (closedBall_subset_ball hr.2 hx),
    fun t ht hl => bd (a.patch h) t ht hl x hx⟩

theorem mixed_source_mass (en : EnergyOrder c k) (sp : SpatialOrder c k) :
    SourceOrderMass c (k+1) := by
  obtain ⟨H,hp,mass⟩ := en
  obtain ⟨L,lp,low⟩ := sp (1/4) (by constructor <;> norm_num) 0
  refine ⟨sourceCost (k+1) H (c.bg (k+1) 0) L (c.mass (k+1)),
    sourceCost_nonneg _ hp (c.massp _),?_⟩
  intro a l hs len
  have ne : l ≠ [] := by intro h;subst l;simp at len
  rw [←len]
  refine a.data.relative_source_mass c.dp a.joint a.hu a.pick (rowWeight_cont _ _ a.rp)
    l hs ne (a.law l ne) hp (c.bgp _ _) lp (sq_nonneg _) ?_ ?_ ?_ (a.gram l hs ne)
  · intro t ht hl
    exact mass a t ht (by omega)
  · intro t ht hl y
    have w := a.bg _ (a.cover.good y) l.length 0 t ht hl _
      (show (a.pick.site y).coord y ∈ modeBall from (a.pick.reg y).2)
    rw [a.cover.eq] at w
    exact w.2 [] (by simp [Short]) le_rfl
  · intro t ht hl y
    have w := low a _ (a.cover.good y) t ht (by omega) _ (ball_subset_closedBall (a.cover.inner y))
    rw [a.cover.eq] at w
    exact (w.2 [] (by simp [Short]) le_rfl).trans
      (mul_le_of_le_one_right lp ((a.cover.chart y).weight_le_one (a.cover.good y).small))

theorem next_energy (en : EnergyOrder c k) (src : SourceOrderMass c (k+1)) :
    EnergyOrder c (k+1) := by
  obtain ⟨H,hp,mass⟩ := en
  obtain ⟨N,np,src⟩ := src
  obtain ⟨G,gp,ctrl⟩ := ScaleSelection.control c.mp c.D
  refine ⟨max H (4*G*rowTransfer c.D*N+1),le_max_of_le_left hp,?_⟩
  intro a l hs len
  rcases Nat.lt_or_eq_of_le len with h|h
  · exact (mass a l hs (by omega)).mono (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sq_nonneg _))
  have ne : l ≠ [] := by intro e;subst l;simp at h
  obtain ⟨_,_,_,_,_,_,_,real,det,hn,_⟩ := a.data.sol a.u a.big
  have t := a.data.row_transfer a.pick a.big ((a.law l ne).approx a.u a.hu)
    a.point real det hn a.rp c.kp c.hd a.region a.small a.tiny gp.le
    (ctrl a.cover (u:=a.u) (fun _ g => g.em)) (src a l hs h)
  exact t.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Ricci5.Kummer.Forms.IndependentMarking
