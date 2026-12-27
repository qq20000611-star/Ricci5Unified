import Ricci5.KummerOrbitLimitMetric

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def ratioField (A B : Two) : Module.End ℝ C2 :=
  if h : formPf A ≠ 0 then slotRatio A B h else 0

theorem ratioField_eval {A B : Two} (h : formPf A ≠ 0) (x : C2) (ξ : ChartDual) :
    ξ (ratioField A B x) = wedgeBracket A ξ (twoSlot B x) / formPf A := by
  rw [ratioField,dite_eq_left h,←slotRatio_slot A B h,wedge_slot,mul_div_cancel_left₀ _ h]

theorem ratioField_regular {B : C2 → ChartTriple} {p : C2}
    (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p) (h : UnitWedge (B p))
    (j k : Fin 3) (x : C2) :
    ContDiffAt ℝ 3 (fun z => ratioField (B z j) (B z k) x) p := by
  have rd (i : Fin 3) (v w : C2) : ContDiffAt ℝ 3 (fun z => B z i ![v,w]) p :=
    (frameRead i v w).contDiff.contDiffAt.comp p (contDiffAt_pi.mpr reg)
  have pfreg : ContDiffAt ℝ 3 (fun z => formPf (B z j)) p := by
    simp only [formPf,pf]
    repeat' first | apply ContDiffAt.neg | apply ContDiffAt.add | apply ContDiffAt.sub |
      apply ContDiffAt.mul | exact rd _ _ _
  have ne : formPf (B p j) ≠ 0 := (h.equal j).trans_ne h.pos.ne'
  have aux (ξ : ChartDual) :
      ContDiffAt ℝ 3 (fun z => ξ (ratioField (B z j) (B z k) x)) p := by
    have num : ContDiffAt ℝ 3 (fun z => wedgeBracket (B z j) ξ (twoSlot (B z k) x)) p := by
      have sl (A : Two) (v w : C2) : twoSlot A v w = A ![v,w] := rfl
      simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        simpleTwo_eval,sl]
      repeat' first | apply ContDiffAt.neg | apply ContDiffAt.add | apply ContDiffAt.sub |
        apply ContDiffAt.mul | exact rd _ _ _ | exact contDiffAt_const
    apply (num.div pfreg ne).congr_of_eventuallyEq
    filter_upwards [pfreg.continuousAt.eventually_ne ne] with z hz
    exact ratioField_eval hz x ξ
  let e := components.toContinuousLinearEquiv
  let f := fun z => ratioField (B z j) (B z k) x
  have cr : ContDiffAt ℝ 3 (fun z => e (f z)) p := by
    apply contDiffAt_pi.mpr
    intro i
    exact aux ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  exact e.symm.contDiff.contDiffAt.comp p cr

def quatField (B : ChartTriple) : Fin 3 → Module.End ℝ C2 :=
  ![-ratioField (B 1) (B 2),ratioField (B 0) (B 2),-ratioField (B 0) (B 1)]

theorem UnitWedge.quatField_eq {B : ChartTriple} (h : UnitWedge B) :
    quatField B = h.quat := by
  have p := (h.equal 1).trans_ne h.pos.ne'
  funext i
  fin_cases i
  · apply LinearMap.ext
    intro v
    change -ratioField (B 1) (B 2) v = h.first (h.second v)
    rw [ratioField,dite_eq_left p,neg_eq_iff_eq_neg]
    apply (slotIso (B 1) p).injective
    change twoSlot (B 1) (slotRatio (B 1) (B 2) p v) = twoSlot (B 1) (-h.first (h.second v))
    rw [slotRatio_slot,←slotRatio_slot (B 0) (B 1) h.pos.ne',map_neg,h.first_sq,
      neg_neg,second,slotRatio_slot]
  · change ratioField (B 0) (B 2) = h.second
    rw [ratioField,dite_eq_left h.pos.ne']
  · change -ratioField (B 0) (B 1) = -h.first
    rw [ratioField,dite_eq_left h.pos.ne']

theorem quatField_regular {B : C2 → ChartTriple} {p : C2}
    (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p) (h : UnitWedge (B p))
    (i : Fin 3) (x : C2) : ContDiffAt ℝ 3 (fun z => quatField (B z) i x) p := by
  fin_cases i
  · exact (ratioField_regular reg h 1 2 x).neg
  · exact ratioField_regular reg h 0 2 x
  · exact (ratioField_regular reg h 0 1 x).neg

/-- Local metric and quaternionic structures, in the normalized zoom coordinates. -/
structure QuaternionPatch (B : C2 → ChartTriple) (x : C2) : Prop where
  unit : UnitWedge (B x)
  regular : ∀ v w, ContDiffAt ℝ 3 (fun z => tripleMetric (B z) v w) x
  operators : ∀ i v, ContDiffAt ℝ 3 (fun z => quatField (B z) i v) x
  positive : ∀ v : C2, v ≠ 0 → 0 < tripleMetric (B x) v v
  symmetric : ∀ v w, tripleMetric (B x) v w = tripleMetric (B x) w v
  square : ∀ i v, quatField (B x) i (quatField (B x) i v) = -v
  product : ∀ v, quatField (B x) 0 (quatField (B x) 1 v) = quatField (B x) 2 v ∧
    quatField (B x) 1 (quatField (B x) 0 v) = -quatField (B x) 2 v
  isometry : ∀ i v w, tripleMetric (B x) (quatField (B x) i v) (quatField (B x) i w) =
    tripleMetric (B x) v w
  fundamental : ∀ i v w, tripleMetric (B x) (quatField (B x) i v) w = signedForm B i x ![v,w]
  closed : ∀ i, extDeriv (signedForm B i) x = 0

theorem quaternionPatch_of_closed {B : C2 → ChartTriple} {p : C2}
    (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p) (h : UnitWedge (B p))
    (cl : ∀ j, extDeriv (fun z => B z j) p = 0) : QuaternionPatch B p := by
  refine ⟨h,tripleMetric_regular reg h,quatField_regular reg h,fun _ hv => h.positive hv,
    h.symmetric,?_,?_,?_,?_,signedForm_closed reg h cl⟩
  · rw [h.quatField_eq]; exact h.quat_sq
  · rw [h.quatField_eq]; exact h.quat_mul
  · rw [h.quatField_eq]; exact h.isometry
  · rw [h.quatField_eq]; exact h.fundamental

theorem PointwiseSolution.quaternion_patch {M : IndependentMarking} {A : Mat}
    {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple} (sol : M.PointwiseSolution A a K q D H u)
    (y : Resolved) :
    ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ),
      i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
      closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
      ∀ x ∈ ball (0:C2) (1/2), QuaternionPatch (fun z j => M.localTriple A u i o r t j z) x := by
  obtain ⟨i,inst,o,r,t,e,hr,ht,dom,reg,eq⟩ := sol.classical y
  refine ⟨i,inst,o,r,t,e,hr,ht,dom,?_⟩
  intro x hx
  exact quaternionPatch_of_closed (fun j => (reg j).contDiffAt (isOpen_ball.mem_nhds hx))
    (unitWedge_of_gram i (eq x hx).2) (eq x hx).1

end Ricci5.Kummer.Forms.IndependentMarking
