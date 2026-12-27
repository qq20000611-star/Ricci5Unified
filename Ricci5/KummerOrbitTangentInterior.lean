import Ricci5.KummerOrbitTangentJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 120000
local instance instTangentInteriorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {W X : Labels × C2 → ChartTriple} {u : Labels}

theorem SpatialEquation.closed_tangent (e : SpatialEquation W X u) (s : SmoothSlice X u)
    (weak : ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j, WeakPatch S (fun x => fderiv ℝ X (u,x) (p,0) j)) (v : Labels × C2) :
    RowsClosed (fun x => fderiv ℝ X (u,x) v) := by
  intro j x hx
  have sm (w : Labels × C2) (y) (hy : y ∈ modeBall) :
      ContDiffAt ℝ ∞ (fun z => fderiv ℝ X (u,z) w j) y :=
    contDiffAt_pi.mp ((s.first w).contDiffAt (isOpen_ball.mem_nhds hy)) j
  refine ⟨sm v x hx,?_,fderiv_const_apply _⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  have hk := isCompact_closedBall x r
  have hi : x ∈ interior (closedBall x r) := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)
  have reg (w : Labels × C2) (y) (hy : y ∈ closedBall x r) :
      ContDiffAt ℝ 2 (fun z => fderiv ℝ X (u,z) w j) y := (sm w y (sub hy)).of_le (by simp)
  have a := (weak v.1 _ hk sub j).2.classical hk (reg _) hi
  have b := (spatial_weak_patch e.sm e.df e.cl hk sub v.2 j).2.classical hk (reg _) hi
  have eq : rowField (fun y => fderiv ℝ X (u,y) v) j =
      (fun y => fderiv ℝ X (u,y) (v.1,0) j) + (fun y => fderiv ℝ X (u,y) (0,v.2) j) := by
    funext y
    change fderiv ℝ X (u,y) v j = ((fderiv ℝ X (u,y) (v.1,0) + fderiv ℝ X (u,y) (0,v.2)) : ChartTriple) j
    rw [←map_add]
    simp
  rw [eq]
  exact (a.add b).2

variable {ι : Type} [TopologicalSpace ι] {U : ι → Labels} {V : ι → Labels × C2}

theorem background_slice_jets (cu : Continuous U) (cv : Continuous V)
    (sw : ∀ i x, ContDiffAt ℝ ∞ W (U i,x)) :
    SliceJets (fun i x => W (U i,x)) ∧ SliceJets (fun i x => fderiv ℝ W (U i,x) (V i)) := by
  constructor
  · intro i x _ b hb z hz
    exact JetAlong.slice (sw i x) (cu.continuousAt.tendsto.comp hb) hz
  · intro i x _ b hb z hz
    let g := fun p : (Labels × (Labels × C2)) × C2 => fderiv ℝ W (p.1.1,p.2) p.1.2
    have cg : ContDiffAt ℝ ∞ g ((U i,V i),x) := by
      have t := (sw i x).fderiv_right (m:=∞) (by simp)
      have a : ContDiffAt ℝ ∞ (fun p : (Labels × (Labels × C2)) × C2 => (p.1.1,p.2)) ((U i,V i),x) := by fun_prop
      have d : ContDiffAt ℝ ∞ (fun p : (Labels × (Labels × C2)) × C2 => p.1.2) ((U i,V i),x) := by fun_prop
      exact (t.comp ((U i,V i),x) a).clm_apply d
    exact JetAlong.slice cg ((cu.prodMk cv).continuousAt.tendsto.comp hb) hz


theorem tangent_interior [FirstCountableTopology ι] [CompactSpace ι]
    (cu : Continuous U) (cv : Continuous V)
    (e : ∀ i, SpatialEquation W X (U i)) (s : ∀ i, SmoothSlice X (U i))
    (weak : ∀ i, ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j, WeakPatch S (fun x => fderiv ℝ X (U i,x) (p,0) j))
    (jets : SliceJets (fun i x => X (U i,x)))
    (base : UniformMass (fun i x => fderiv ℝ X (U i,x) (V i)) 0) :
    UniformMass (fun i x => fderiv ℝ X (U i,x) (V i)) 3 := by
  let P := fun i x => coupledSymbol (W (U i,x)) (X (U i,x))
  let Y := fun i x => fderiv ℝ X (U i,x) (V i)
  obtain ⟨w,v⟩ := background_slice_jets (W:=W) cu cv (fun i => (e i).sw)
  obtain ⟨coef,src⟩ := SliceJets.coupled (Y:=Y) w jets v (fun i x hx => (e i).eq x hx (V i))
  have reg (i : ι) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (P i) x := by
    have a := ((SmoothSlice.of_smooth (F:=W) (u:=U i) (e i).sw).smooth).contDiffAt (isOpen_ball.mem_nhds hx)
    have b := (s i).smooth.contDiffAt (isOpen_ball.mem_nhds hx)
    have t := (coupledSymbol_smooth.contDiffAt (x:=(W (U i,x),X (U i,x)))).comp x (a.prodMk b)
    exact t
  have sys : InteriorSystem P Y := InteriorSystem.of_compact reg
    (fun i => (e i).closed_tangent (s i) (weak i) (V i)) (fun i => (e i).neg) coef.triple
  have ss (i : ι) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (applyTriple (P i) (Y i)) x :=
    applyTriple_reg (reg i x hx) ((sys.closed i).reg x hx)
  exact sys.linear base ((src.sup (fun i x hx => (ss i x hx).contDiffWithinAt)).mass ss)
    (coef.sup (fun i x hx => (reg i x hx).contDiffWithinAt))


theorem UniformMass.from_tangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Labels × C2 → E} {a : ℝ} {n : ℕ}
    (df : ∀ u ∈ closedBall (0:Labels) a, ∀ x ∈ modeBall, DifferentiableAt ℝ B (u,x))
    (base : UniformMass (fun i : closedBall (0:Labels) a => fun x => B (i.val,x)) n)
    (tan : UniformMass (fun i : JointDirections a => familyTangent B i) n) :
    UniformMass (fun i : closedBall (0:Labels) a => fun x => B (i.val,x)) (n+1) := by
  intro r hr
  obtain ⟨A,ap,low⟩ := base r hr
  obtain ⟨D,_,high⟩ := tan r hr
  refine ⟨max A D,ap.trans (le_max_left _ _),?_⟩
  intro i l hs hl
  cases l with
  | nil => exact le_max_of_le_left (low i [] hs (Nat.zero_le n))
  | cons v l =>
    have hv := hs v (by simp)
    let w : closedBall (0:Labels × C2) 1 :=
      ⟨(0,v),by simpa [mem_closedBall_zero_iff,Prod.norm_def] using hv⟩
    have h : Short l := fun z hz => hs z (by simp [hz])
    apply le_max_of_le_right
    refine le_trans (le_of_eq ?_) (high (i,w) l h (by simpa using hl))
    unfold massOf
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    have g : along v (fun y => B (i.val,y)) =ᶠ[𝓝 x] familyTangent B (a:=a) (i,w) := by
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hr.2 hx)] with y hy
      have u : HasFDerivAt (fun z => (i.val,z)) (ContinuousLinearMap.inr ℝ Labels C2) y :=
        (hasFDerivAt_const i.val y).prodMk (hasFDerivAt_id (𝕜:=ℝ) y)
      exact DFunLike.congr_fun (((df i.val i.property y hy).hasFDerivAt.comp y u).fderiv) v
    simp only [jetList,(jet_germ l g).self_of_nhds]

end Ricci5.Kummer.Forms.IndependentMarking
