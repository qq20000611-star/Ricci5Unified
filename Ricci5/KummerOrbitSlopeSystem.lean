import Ricci5.KummerOrbitSlopeBounds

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
local instance instSlopeSystemTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


variable {ι : Type} {b : ModeSite} {p : Labels}

theorem SpatialJets.on_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Labels × C2 → E} (h : SpatialJets F d) (ha : a < d)
    {U : ι → Labels} (hu : ∀ i, U i ∈ closedBall (0:Labels) a) (n : ℕ) :
    UniformJetSup (fun i y => F (U i,y)) n := by
  intro r hr
  obtain ⟨D,dp,bd⟩ := h.bounded (n:=n) ha r hr
  exact ⟨D,dp,fun i => bd ⟨_,hu i⟩⟩

theorem VariationData.site_system (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (hb : CommonSite M (closedBall 0 d) b)
    (ha : a < d/2) {U : ι → Labels} (hu : ∀ i, U i ∈ closedBall (0:Labels) a)
    {Z : ι → C2 → ChartTriple} (cl : ∀ i, RowsClosed (Z i)) :
    InteriorSystem (fun i => siteSymbol M A T (U i) b) Z := by
  have j := (data.symbol_jets hd mix b hb).space
  have sub : closedBall (0:Labels) a ⊆ ball (0:Labels) (d/2) := closedBall_subset_ball ha
  refine ⟨fun i x hx => (j.sm _ (sub (hu i))).contDiffAt (isOpen_ball.mem_nhds hx),cl,?_⟩
  intro r hr
  have inc : closedBall (0:Labels) a ×ˢ closedBall (0:C2) r ⊆ spatialDomain (d/2) :=
    prod_mono sub (closedBall_subset_ball hr.2)
  have cp := (isCompact_closedBall (0:Labels) a).prod (isCompact_closedBall (0:C2) r)
  have ct := (j.continuous.prodMk j.gradient.continuous).mono inc
  refine ⟨_,cp.image_of_continuousOn ct,?_,fun i x hx => ⟨(U i,x),⟨hu i,hx⟩,rfl⟩⟩
  rintro _ ⟨⟨u,x⟩,hx,rfl⟩
  have m : u ∈ closedBall (0:Labels) d :=
    closedBall_subset_closedBall (by linarith : a ≤ d) hx.1
  obtain ⟨_,_,_,_,_,_,_,real,det,hn,kp,small,pt⟩ := data.sol u m
  exact pt.coupled_negative real det hn kp small b (hb u m) (inc hx).2

theorem ResponseLaw.slope_closed (h : ResponseLaw M A T d Y R)
    (hb : CommonSite M (closedBall 0 d) b) (ha : a < d/2) (i : SlopeIndex a p) :
    RowsClosed (slopeSlice (chartView Y b) i) := by
  intro j x hx
  have a' (u) (hu : u ∈ closedBall (0:Labels) a) : Mode.ClosedTwoAt (rowField (Y u b) j) x := by
    have t := h.closed b hb u (closedBall_subset_ball ha hu) j x hx
    exact ⟨t.1.of_le (by simp),t.2.1⟩
  have m := ((a' _ i.finish).sub (a' _ i.start)).smul i.t⁻¹
  exact ⟨contDiffAt_pi.mp ((slopeSlice_regular (h.jets b hb) ha i).contDiffAt
    (isOpen_ball.mem_nhds hx)) j,m.2,fderiv_const_apply _⟩

theorem SiteLipschitz.slope_base (h : SiteLipschitz M d Y) (ha : a < d/2)
    (hb : CommonSite M (closedBall 0 d) b) (p : Labels) :
    UniformMass (fun i : SlopeIndex a p => slopeSlice (chartView Y b) i) 0 := by
  intro r hr
  obtain ⟨C,cp,bd⟩ := h a ha b hb r hr
  refine ⟨C*‖p‖^2,by positivity,?_⟩
  intro i l _ hl
  have e : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst l
  simp only [jetList,massOf,Pi.one_apply,one_pow,one_mul,slopeSlice,norm_smul,
    norm_inv,mul_pow,inv_pow,chartView]
  rw [integral_const_mul]
  by_cases q : i.t = 0
  · simp [q]; positivity
  rw [inv_mul_le_iff₀ (by positivity)]
  have t := bd _ i.start _ i.finish
  rw [add_sub_cancel_left,norm_smul,mul_pow] at t
  exact t.trans_eq (by ring)


theorem ResponseLaw.slope_source (h : ResponseLaw M A T d Y R)
    (hb : CommonSite M (closedBall 0 d) b) (ha : a < d/2)
    (sym : MixedJets (chartView (siteSymbol M A T) b) (d/2)) (p : Labels) (n : ℕ) :
    UniformMass (fun i : SlopeIndex a p =>
      applyTriple (siteSymbol M A T i.u b) (slopeSlice (chartView Y b) i)) n := by
  let F := chartView (siteSymbol M A T) b
  let Q := fun i : SlopeIndex a p => slopeSlice F i
  let V := fun i : SlopeIndex a p => Y (i.u+i.t • p) b
  let H := fun i : SlopeIndex a p => slopeSlice (chartView R b) i
  let G := fun i => chainField (Q i) (V i)
  have q (i : SlopeIndex a p) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (Q i) x :=
    (slopeSlice_regular sym.space ha i).contDiffAt (isOpen_ball.mem_nhds hx)
  have v (i : SlopeIndex a p) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (V i) x :=
    (h.closed b hb _ (closedBall_subset_ball ha i.finish)).reg x hx
  have r (i : SlopeIndex a p) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (H i) x :=
    (slopeSlice_regular (h.rhs b hb).space ha i).contDiffAt (isOpen_ball.mem_nhds hx)
  have m : UniformMass V n := ((h.jets b hb).on_family ha
    (U:=fun i : SlopeIndex a p => i.u+i.t • p) (fun i => i.finish) n).mass v
  have g (i) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (G i) x := chainField_reg (q i x hx) (v i x hx)
  have mg : UniformMass G n := m.chain (sym.slope_bound ha p) q v (fun _ _ _ => rfl)
  let L := -ContinuousLinearMap.id ℝ (Fin 3 → Period)
  have mh : UniformMass H n := ((h.rhs b hb).slope_bound ha p).mass r
  refine mh.sum_eq (mg.linear_map g L) r (fun i x hx => L.contDiff.contDiffAt.comp x (g i x hx)) ?_
  intro i x hx
  have eq (u) (hu : u ∈ closedBall (0:Labels) a) : siteSymbol M A T u b x (Y u b x) = R u b x :=
    h.eq b hb (u,x) ⟨closedBall_subset_ball ha hu,hx⟩
  simp only [applyTriple,H,Q,V,F,G,L,chainField,slopeSlice,chartView,Function.comp_apply,
    Pi.add_apply,_root_.neg_apply,ContinuousLinearMap.id_apply,
    _root_.smul_apply,_root_.sub_apply,map_smul,map_sub,eq _ i.start,eq _ i.finish,smul_sub,smul_neg]
  abel

theorem ResponseLaw.slope_estimate (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (hb : CommonSite M (closedBall 0 d) b)
    (ha : a < d/2) (p : Labels) (n : ℕ) :
    UniformMass (fun i : SlopeIndex a p => slopeSlice (chartView Y b) i) n ∧
    UniformJetSup (fun i : SlopeIndex a p => slopeSlice (chartView Y b) i) n := by
  have sym := data.symbol_jets hd mix b hb
  have sys := data.site_system hd mix hb ha (U:=fun i : SlopeIndex a p => i.u)
    (fun i => i.start) (h.slope_closed hb ha)
  have base := (h.lipschitz data hd mix).slope_base ha hb p
  have est (k) := sys.linear base (h.slope_source hb ha sym p k)
    (sym.space.on_family ha (U:=fun i : SlopeIndex a p => i.u) (fun i => i.start) k)
  exact ⟨est n,(est (n+4)).embed (fun i => slopeSlice_regular (h.jets b hb) ha i)⟩

end Ricci5.Kummer.Forms.IndependentMarking
