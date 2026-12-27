import Ricci5.KummerOrbitHigherSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 160000
local instance instHigherStepTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {a : ℝ} {W X : Labels × C2 → ChartTriple} {n : ℕ}

def spatialPart {a : ℝ} (i : JointDirections a) : Labels × C2 := (0,i.2.val.2)

theorem spatial_germ (h : InteriorFour X a) (i : JointDirections a) {x : C2} (hx : x ∈ modeBall) :
    (fun y => fderiv ℝ X (i.1.val,y) (spatialPart i)) =ᶠ[𝓝 x]
      along i.2.val.2 (fun y => X (i.1.val,y)) := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have u : HasFDerivAt (fun z => (i.1.val,z)) (ContinuousLinearMap.inr ℝ Labels C2) y :=
    (hasFDerivAt_const i.1.val y).prodMk (hasFDerivAt_id (𝕜:=ℝ) y)
  exact (DFunLike.congr_fun ((((h.smooth i).diff y hy).hasFDerivAt.comp y u).fderiv) i.2.val.2).symm

theorem spatial_short (i : JointDirections a) : ‖i.2.val.2‖ ≤ 1 := by
  have t := mem_closedBall_zero_iff.mp i.2.property
  rw [Prod.norm_def] at t
  exact (max_le_iff.mp t).2

theorem spatial_mass (h : InteriorFour X a)
    (m : UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) (n+1)) :
    UniformMass (fun i : JointDirections a => fun x => fderiv ℝ X (i.1.val,x) (spatialPart i)) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := m r hr
  refine ⟨D,dp,?_⟩
  intro i l hs hl
  refine le_trans (le_of_eq ?_) (bd i.1 _ (hs.cons (spatial_short i)) (by simp [hl]))
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  simp only [jetList,(jet_germ l (spatial_germ h i (closedBall_subset_ball hr.2 hx))).self_of_nhds]

theorem spatial_sup (h : InteriorFour X a)
    (m : UniformJetSup (fun i : JointDirections a => fun x => X (i.1.val,x)) (n+1)) :
    UniformJetSup (fun i : JointDirections a => fun x => fderiv ℝ X (i.1.val,x) (spatialPart i)) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := m r hr
  refine ⟨D,dp,?_⟩
  intro i l hs hl x hx
  rw [(jet_germ l (spatial_germ h i (closedBall_subset_ball hr.2 hx))).self_of_nhds]
  exact bd i _ (hs.cons (spatial_short i)) (by simp [hl]) x hx

theorem spatial_raise (h : InteriorFour X a)
    (m : UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) n)
    (t : UniformMass (fun i : JointDirections a => fun x => fderiv ℝ X (i.1.val,x) (spatialPart i)) n) :
    UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) (n+1) := by
  intro r hr
  obtain ⟨A,ap,low⟩ := m r hr
  obtain ⟨D,_,high⟩ := t r hr
  refine ⟨max A D,ap.trans (le_max_left _ _),?_⟩
  intro i l hs hl
  cases l with
  | nil => exact le_max_of_le_left (low i [] hs (Nat.zero_le n))
  | cons v l =>
    have hv := hs v (by simp)
    let w : closedBall (0:Labels × C2) 1 :=
      ⟨(0,v),by simpa [mem_closedBall_zero_iff,Prod.norm_def] using hv⟩
    have sh : Short l := fun z hz => hs z (by simp [hz])
    apply le_max_of_le_right
    refine le_trans (le_of_eq ?_) (high (i,w) l sh (by simpa using hl))
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    have g := spatial_germ h (i,w) (closedBall_subset_ball hr.2 hx)
    simp only [jetList,(jet_germ l g).self_of_nhds]
    rfl


theorem spatial_increment (h : InteriorFour X a)
    (e : ∀ i : JointDirections a, SpatialEquation W X i.1.val)
    (m : UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) (n+1))
    {k : ℕ} (cp : CompactJets (fun i : JointDirections a => fun x => X (i.1.val,x)) (k+1))
    (split : n ≤ k+1+k) :
    UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) (n+2) := by
  let U := fun i : JointDirections a => i.1.val
  let V := fun i : JointDirections a => spatialPart i
  have cu : Continuous U := by unfold U; fun_prop
  have cv : Continuous V := by unfold V spatialPart; fun_prop
  let P := fun i x => coupledSymbol (W (U i,x)) (X (U i,x))
  let Y := fun i x => fderiv ℝ X (U i,x) (V i)
  obtain ⟨w,v⟩ := background_slice_jets (W:=W) cu cv (fun i => (e i).sw)
  obtain ⟨coef,_⟩ := SliceJets.coupled (Y:=Y) w h.jets v (fun i x hx => (e i).eq x hx (V i))
  have reg (i : JointDirections a) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (P i) x := by
    have b := (h.smooth i).smooth.contDiffAt (isOpen_ball.mem_nhds hx)
    have c := ((SmoothSlice.of_smooth (F:=W) (u:=U i) (e i).sw).smooth).contDiffAt (isOpen_ball.mem_nhds hx)
    have t := (coupledSymbol_smooth.contDiffAt (x:=(W (U i,x),X (U i,x)))).comp x (c.prodMk b)
    exact t
  have cl (i) : RowsClosed (Y i) := by
    intro j x hx
    obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
    have hk := isCompact_closedBall x r
    have sm (y) (hy : y ∈ modeBall) : ContDiffAt ℝ ∞ (rowField (Y i) j) y :=
      contDiffAt_pi.mp (((h.smooth i).first (V i)).contDiffAt (isOpen_ball.mem_nhds hy)) j
    have c := (spatial_weak_patch (e i).sm (e i).df (e i).cl hk sub i.2.val.2 j).2.classical hk
      (fun y hy => (sm y (sub hy)).of_le (by simp))
      (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr))
    exact ⟨sm x hx,c.2,fderiv_const_apply _⟩
  have sys : InteriorSystem P Y := InteriorSystem.of_compact reg cl (fun i => (e i).neg) coef.triple
  have mx : UniformMass (fun i x => X (U i,x)) (n+1) := by
    intro r hr
    obtain ⟨D,dp,bd⟩ := m r hr
    exact ⟨D,dp,fun i => bd i.1⟩
  obtain ⟨pm,src⟩ := higher_source (W:=W) (X:=X) cu cv e h.smooth mx
  have cw := (compact_background (k:=k+1) (W:=W) cu cv (fun i => (e i).sw)).1
  have pc : CompactJets P (k+1) := (cw.prod cp).post coupledSymbol_smooth
  have ps := pc.sup (fun i x hx => (reg i x hx).contDiffWithinAt)
  have ys := spatial_sup h (cp.sup (fun i => (h.smooth i).smooth))
  have prev := spatial_mass h m
  exact spatial_raise h m (sys.raise prev src (sys.products prev pm ps ys split))


theorem InteriorFive.nine (h : InteriorFive X a) (e : ∀ i : JointDirections a, SpatialEquation W X i.1.val) :
    UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) 9 := by
  have m5 := h.bounds.2.2
  have m6 := spatial_increment h.toInteriorFour e m5 h.compact (by decide)
  have m7 := spatial_increment h.toInteriorFour e m6 h.compact (by decide)
  have m8 := spatial_increment h.toInteriorFour e m7 h.compact (by decide)
  exact spatial_increment h.toInteriorFour e m8 h.compact (by decide)

end Ricci5.Kummer.Forms.IndependentMarking
