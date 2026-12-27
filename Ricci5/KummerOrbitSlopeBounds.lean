import Ricci5.KummerOrbitSpatialExchange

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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d a : ℝ}
  {F : Labels × C2 → E} {p : Labels} {n : ℕ}

theorem SpatialJets.bounded (h : SpatialJets F d) (ha : a < d) :
    UniformJetSup (fun i : closedBall (0:Labels) a => fun x => F (i.val,x)) n := by
  refine uniform_of_continuous_jets (fun i => h.sm _ (closedBall_subset_ball ha i.property)) ?_
  intro k _
  have c : Continuous (fun z : (closedBall (0:Labels) a) × C2 => (z.1.val,z.2)) := by fun_prop
  exact (h.ct k).comp (f:=fun z : (closedBall (0:Labels) a) × C2 => (z.1.val,z.2)) c.continuousOn
    (fun z hz => ⟨closedBall_subset_ball ha z.1.property,hz.2⟩)

structure SlopeIndex (a : ℝ) (p : Labels) where
  u : Labels
  t : ℝ
  start : u ∈ closedBall (0:Labels) a
  finish : u+t • p ∈ closedBall (0:Labels) a

def slopeSlice (F : Labels × C2 → E) (i : SlopeIndex a p) (x : C2) :=
  i.t⁻¹ • (F (i.u+i.t • p,x) - F (i.u,x))

theorem SlopeIndex.path (i : SlopeIndex a p) {s : ℝ} (hs : s ∈ segment ℝ 0 i.t) :
    i.u+s • p ∈ closedBall (0:Labels) a := by
  obtain ⟨c,b,hc,hb,e,rfl⟩ := hs
  have t := convex_closedBall (0:Labels) a i.start i.finish hc hb e
  rw [show i.u+(c • (0:ℝ)+b • i.t) • p = c • i.u + b • (i.u+i.t • p) by
    simp only [mul_zero,zero_add,smul_add,←add_assoc,←add_smul,e,one_smul,smul_eq_mul,mul_smul]]
  exact t

theorem slopeSlice_regular (h : SpatialJets F d) (ha : a < d) (i : SlopeIndex a p) :
    ContDiffOn ℝ ∞ (slopeSlice F i) modeBall :=
  ((h.sm _ (closedBall_subset_ball ha i.finish)).sub
    (h.sm _ (closedBall_subset_ball ha i.start))).const_smul _

theorem jet_slopeSlice (h : SpatialJets F d) (ha : a < d) (i : SlopeIndex a p)
    (l : List C2) {x : C2} (hx : x ∈ modeBall) :
    jetList l (slopeSlice F i) x =
      i.t⁻¹ • (jetList l (fun y => F (i.u+i.t • p,y)) x - jetList l (fun y => F (i.u,y)) x) := by
  have f := (h.sm _ (closedBall_subset_ball ha i.finish)).contDiffAt (isOpen_ball.mem_nhds hx)
  have g := (h.sm _ (closedBall_subset_ball ha i.start)).contDiffAt (isOpen_ball.mem_nhds hx)
  have t := jet_linear (B:=(fun y => F (i.u+i.t • p,y)) - (fun y => F (i.u,y))) l (i.t⁻¹ • ContinuousLinearMap.id ℝ E) (f.sub g)
  rw [jet_sub_finite (n:=l.length) (f.of_le (by simp)) (g.of_le (by simp)) l le_rfl] at t
  exact t

theorem MixedJets.slope_bound (h : MixedJets F d) (ha : a < d) (p : Labels) :
    UniformJetSup (fun i : SlopeIndex a p => slopeSlice F i) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := (h.first (p,0)).bounded (n:=n) ha r hr
  refine ⟨D,dp,?_⟩
  intro i l hs hl x hx
  have m : x ∈ modeBall := closedBall_subset_ball hr.2 hx
  let f := fun t : ℝ => jetList l (fun y => F (i.u+t • p,y)) x
  let g := fun t : ℝ => jetList l (fun y => fderiv ℝ F (i.u+t • p,y) (p,0)) x
  have a' (t : ℝ) (ht : t ∈ segment ℝ 0 i.t) : HasDerivAt f (g t) t :=
    (h.line p).jets h.space (h.first (p,0)) l i.u t (closedBall_subset_ball ha (i.path ht)) x m
  have b (t : ℝ) (ht : t ∈ segment ℝ 0 i.t) : ‖g t‖ ≤ Real.sqrt D :=
    Real.le_sqrt_of_sq_le (bd ⟨_,i.path ht⟩ l hs hl x hx)
  have e := (convex_segment (0:ℝ) i.t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (a' t ht).hasDerivWithinAt) b (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  simp only [f,zero_smul,add_zero,sub_zero] at e
  rw [jet_slopeSlice h.space ha i l m,norm_smul,norm_inv]
  by_cases z : i.t = 0
  · simpa [z] using dp
  apply (Real.le_sqrt (by positivity) dp).mp
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr z),mul_comm]
  exact e

end Ricci5.Kummer.Forms.IndependentMarking
