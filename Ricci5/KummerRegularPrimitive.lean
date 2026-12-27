import Ricci5.KummerPrimitiveGluing
import Ricci5.KummerRoughRegular
import Ricci5.KummerCoordinateBasis

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Primitives on the complement of the lifted half-lattice in ℂ². -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open Metric Hopf

theorem cross_primitive {G : Set ℂ} (ho : IsOpen G) (hc : IsConnected G)
    {w : One C2 ℝ} (hw : ClosedOn w ((G ×ˢ univ) ∪ (univ ×ˢ G))) :
    ∃ f, PrimitiveOn w ((G ×ˢ univ) ∪ (univ ×ˢ G)) f := by
  obtain ⟨z,hz⟩ := hc.nonempty
  choose r rp sub using fun x : G => Metric.isOpen_iff.mp ho x.val x.property
  let p : G := ⟨z,hz⟩
  let D (i : G) := ball i.val (r i)
  have own (i) : i.val ∈ D i := mem_ball_self (rp i)
  have op (i) : IsOpen (D i) := isOpen_ball
  have cv (i) : Convex ℝ (D i) := convex_ball _ _
  apply glue_primitives (ho.prod isOpen_univ) (isOpen_univ.prod ho)
  · rw [show (G ×ˢ (univ : Set ℂ)) ∩ (univ ×ˢ G) = G ×ˢ G by ext; simp]
    exact hc.isPreconnected.prod hc.isPreconnected
  · let π₁ (i : G ×ˢ (univ : Set ℂ)) : G := ⟨i.val.1,i.property.1⟩
    apply primitive_tubes hw (isOpen_univ.prod (op p)) (convex_univ.prod (cv p))
      (fun _ h => Or.inr ⟨h.1,sub p h.2⟩)
      (fun i => D (π₁ i) ×ˢ univ) (fun i => (op _).prod isOpen_univ)
      (fun i => (cv _).prod convex_univ) (fun i _ h => Or.inl ⟨sub (π₁ i) h.1,h.2⟩)
      (fun i _ h => ⟨sub (π₁ i) h.1,h.2⟩) (fun i => ⟨own (π₁ i),mem_univ _⟩)
    rintro i j ⟨x,hi,hj⟩
    exact ⟨(x.1,z),⟨⟨hi.1,mem_univ _⟩,⟨hj.1,mem_univ _⟩⟩,mem_univ _,own p⟩
  · let π₂ (i : (univ : Set ℂ) ×ˢ G) : G := ⟨i.val.2,i.property.2⟩
    apply primitive_tubes hw ((op p).prod isOpen_univ) ((cv p).prod convex_univ)
      (fun _ h => Or.inl ⟨sub p h.1,h.2⟩)
      (fun i => univ ×ˢ D (π₂ i)) (fun i => isOpen_univ.prod (op _))
      (fun i => convex_univ.prod (cv _)) (fun i _ h => Or.inr ⟨h.1,sub (π₂ i) h.2⟩)
      (fun i _ h => ⟨h.1,sub (π₂ i) h.2⟩) (fun i => ⟨mem_univ _,own (π₂ i)⟩)
    rintro i j ⟨x,hi,hj⟩
    exact ⟨(z,x.2),⟨⟨mem_univ _,hi.2⟩,⟨mem_univ _,hj.2⟩⟩,own p,mem_univ _⟩

def freePlane : Set ℂ := {z | ¬ (-(z.re : UnitAddCircle) = z.re ∧ -(z.im : UnitAddCircle) = z.im)}
def freeCover : Set C2 := {z | quotientPoint (periods z) ∈ regular}

theorem torus_free (t : Torus) : quotientPoint t ∈ regular ↔ -t ≠ t := by
  constructor
  · intro h e
    obtain ⟨b,hb,_⟩ := (fixed_iff_halfPeriod t).mp e
    exact h ⟨b,congrArg quotientPoint hb⟩
  · rintro h ⟨b,hb⟩
    rcases (Quotient.exact hb : signSetoid.r (halfPeriod b) t) with e|e
    · rw [←e,neg_halfPeriod] at h
      exact h rfl
    exact h (e.symm.trans (by simpa only [neg_halfPeriod,neg_neg] using congrArg Neg.neg e))

private theorem basis_cross : @freeCover squareShape = (freePlane ×ˢ univ) ∪ (univ ×ˢ freePlane) := by
  ext x
  have h : -(@periods squareShape) x = (@periods squareShape) x ↔
      (-(x.1.re : UnitAddCircle) = x.1.re ∧ -(x.1.im : UnitAddCircle) = x.1.im) ∧
      (-(x.2.re : UnitAddCircle) = x.2.re ∧ -(x.2.im : UnitAddCircle) = x.2.im) := by
    constructor
    · intro e
      exact ⟨⟨congrFun e 0,congrFun e 1⟩,congrFun e 2,congrFun e 3⟩
    rintro ⟨⟨a,b⟩,c,d⟩
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  simp only [freeCover,mem_ofPred_eq,torus_free,ne_eq,h,mem_union,mem_prod,mem_univ,
    and_true,true_and,freePlane]
  tauto

theorem freePlane_open : IsOpen freePlane := by
  have a : Continuous (fun z : ℂ => (z.re : UnitAddCircle)) :=
    (AddCircle.continuous_mk' _).comp Complex.continuous_re
  have b : Continuous (fun z : ℂ => (z.im : UnitAddCircle)) :=
    (AddCircle.continuous_mk' _).comp Complex.continuous_im
  exact ((isClosed_eq a.neg a).inter (isClosed_eq b.neg b)).isOpen_compl

theorem freePlane_connected : IsConnected freePlane := by
  have c : freePlaneᶜ.Countable := by
    apply ((@FlatHodge.countable_lifts squareShape).image first).mono
    intro z hz
    have no : (z,(0:ℂ)) ∉ @freeCover squareShape := by
      rw [basis_cross]
      simp [show z ∉ freePlane from hz,show (0:ℂ) ∉ freePlane by simp [freePlane]]
    have fixed : -(@periods squareShape) (z,0) = (@periods squareShape) (z,0) := by
      exact not_not.mp (mt (torus_free _).mpr no)
    obtain ⟨b,hb,_⟩ := (fixed_iff_halfPeriod _).mp fixed
    exact ⟨pair z 0,⟨b,hb⟩,rfl⟩
  have rk : 1 < Module.rank ℝ ℂ := by rw [←Module.finrank_eq_rank]; norm_num
  simpa only [compl_compl] using c.isConnected_compl_of_one_lt_rank rk

/-- The real coordinates in which the deck group acts by integral translations. -/
def latticeChange : C2 ≃L[ℝ] C2 :=
  let A := RealCoordinates.components.toContinuousLinearEquiv
  (A.trans toBasis).trans A.symm

theorem freeCover_cross : freeCover =
    latticeChange.symm '' ((freePlane ×ˢ univ) ∪ (univ ×ˢ freePlane)) := by
  rw [←basis_cross]
  have e (x : C2) : (@periods squareShape) (latticeChange x) = periods x := by
    change basisWrap (RealCoordinates.components
      (RealCoordinates.components.symm (toBasis (RealCoordinates.components x)))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  ext x
  constructor
  · intro h
    refine ⟨latticeChange x, ?_, latticeChange.symm_apply_apply x⟩
    change quotientPoint ((@periods squareShape) (latticeChange x)) ∈ regular
    rw [e]
    exact h
  · rintro ⟨z,hz,rfl⟩
    change quotientPoint (periods (latticeChange.symm z)) ∈ regular
    rw [←e,latticeChange.apply_symm_apply]
    exact hz

theorem freeCover_primitive {w : One C2 ℝ} (hw : ClosedOn w freeCover) :
    ∃ f, PrimitiveOn w freeCover f := by
  rw [freeCover_cross] at hw ⊢
  let A := latticeChange.symm
  let W : One C2 ℝ := fun z => (w (A z)).comp A.toContinuousLinearMap
  have cl : ClosedOn W ((freePlane ×ˢ univ) ∪ (univ ×ˢ freePlane)) := by
    intro z hz
    obtain ⟨d,c⟩ := hw (A z) ⟨z,hz,rfl⟩
    have der := (d.hasFDerivAt.comp z A.hasFDerivAt).clm_comp
      (hasFDerivAt_const (𝕜:=ℝ) A.toContinuousLinearMap z)
    have dw : DifferentiableAt ℝ W z := der.differentiableAt
    refine ⟨dw,?_⟩
    ext v
    have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
    rw [hv,dOne_apply dw,show fderiv ℝ W z = _ from der.fderiv]
    have eq := (dOne_apply d (A (v 0)) (A (v 1))).symm.trans
      (congrArg (fun B : Two => B ![A (v 0),A (v 1)]) c)
    simpa [Function.comp_def] using eq
  obtain ⟨f,hf⟩ := cross_primitive freePlane_open freePlane_connected cl
  refine ⟨f ∘ A.symm, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hd : HasFDerivAt f (W z) (A.symm (A z)) := by rw [A.symm_apply_apply]; exact hf z hz
  have de : (W z).comp A.symm.toContinuousLinearMap = w (A z) := by
    apply ContinuousLinearMap.ext
    intro v
    change w (A z) (A (A.symm v)) = _
    rw [A.apply_symm_apply]
  exact de ▸ hd.comp (A z) A.symm.hasFDerivAt

end Ricci5.Kummer.Forms.IndependentMarking
