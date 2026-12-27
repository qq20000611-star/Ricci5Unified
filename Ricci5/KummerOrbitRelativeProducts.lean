import Ricci5.KummerOrbitHigherResponse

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
local instance instRelativeProductsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


abbrev LabelPairs := List (List Labels × List Labels)

def derivePairs (p : Labels) : LabelPairs → LabelPairs
  | [] => []
  | (l,r) :: t => (l,p::r) :: (p::l,r) :: derivePairs p t

def lowerPairs (base : Bool) : List Labels → LabelPairs
  | [] => []
  | [p] => if base then [([],[p])] else []
  | p::q::l => (q::l,[p]) :: derivePairs p (lowerPairs base (q::l))

def pairSum (B : ChartTriple →L[ℝ] ChartTriple →L[ℝ] Period)
    (X W : Labels × C2 → ChartTriple) : LabelPairs → Labels × C2 → Period
  | [] => fun _ => 0
  | (l,r) :: t => fun z => B (relativeJet l X z) (relativeJet r W z) + pairSum B X W t z

theorem derivePairs_mem {p : Labels} {t : LabelPairs} {a : List Labels × List Labels}
    (ha : a ∈ derivePairs p t) :
    ∃ b ∈ t, a = (b.1,p::b.2) ∨ a = (p::b.1,b.2) := by
  induction t with
  | nil => simp [derivePairs] at ha
  | cons h t ih =>
    rcases h with ⟨l,r⟩
    rw [derivePairs,List.mem_cons,List.mem_cons] at ha
    rcases ha with h|h|h
    · exact ⟨(l,r),List.mem_cons_self,Or.inl h⟩
    · exact ⟨(l,r),List.mem_cons_self,Or.inr h⟩
    obtain ⟨b,hb,e⟩ := ih h
    exact ⟨b,List.mem_cons_of_mem _ hb,e⟩

theorem lowerPairs_orders (base : Bool) (l : List Labels) :
    ∀ a ∈ lowerPairs base l,
      a.1.length + a.2.length = l.length ∧ a.1.length < l.length ∧
      (base = false → a.2.length < l.length) ∧ a.1.Sublist l ∧ a.2.Sublist l := by
  induction l with
  | nil => simp [lowerPairs]
  | cons p l ih =>
    cases l with
    | nil =>
      cases base <;> simp [lowerPairs]
    | cons q l =>
      intro a ha
      rw [lowerPairs,List.mem_cons] at ha
      rcases ha with rfl|h
      · refine ⟨by simp,by simp,by simp, List.sublist_cons_of_sublist _ (List.Sublist.refl _),?_⟩
        exact List.Sublist.cons_cons _ (List.nil_sublist _)
      obtain ⟨b,hb,e⟩ := derivePairs_mem h
      obtain ⟨eq,le,lt,m,n⟩ := ih b hb
      rcases e with rfl|rfl
      · refine ⟨?_,?_,fun h => by have k := lt h; simp only [List.length_cons] at k ⊢; omega,m.cons _,n.cons_cons _⟩ <;> simp only [List.length_cons] at * <;> omega
      · refine ⟨?_,?_,fun h => by have k := lt h; simp only [List.length_cons] at k ⊢; omega,m.cons_cons _,n.cons _⟩ <;> simp only [List.length_cons] at * <;> omega

theorem pairSum_derivative (B : ChartTriple →L[ℝ] ChartTriple →L[ℝ] Period)
    {X W : Labels × C2 → ChartTriple} {z : Labels × C2}
    (sx : ContDiffAt ℝ ∞ X z) (sw : ContDiffAt ℝ ∞ W z) (p : Labels) (t : LabelPairs) :
    ContDiffAt ℝ ∞ (pairSum B X W t) z ∧
    paramDiff p (pairSum B X W t) z = pairSum B X W (derivePairs p t) z := by
  induction t with
  | nil => simp [pairSum,derivePairs,paramDiff,contDiffAt_const]
  | cons h t ih =>
    rcases h with ⟨l,r⟩
    have a := relativeJet_smooth l sx
    have b := relativeJet_smooth r sw
    have da := HasFDerivAt.comp (G:=ChartTriple →L[ℝ] Period) z B.hasFDerivAt (a.differentiableAt (by simp)).hasFDerivAt
    have d := (da.clm_apply (b.differentiableAt (by simp)).hasFDerivAt).add
      (ih.1.differentiableAt (by simp)).hasFDerivAt
    rw [pairSum]
    have cb : ContDiff ℝ ∞ (fun w => B w) := by
      let _ := two_finite
      apply contDiff_clm_apply_iff.mpr
      intro y
      exact (B.flip y).contDiff
    have c := cb.contDiffAt.comp z a
    refine ⟨(c.clm_apply b).add ih.1,(DFunLike.congr_fun d.fderiv (p,(0:C2))).trans ?_⟩
    simp only [derivePairs,pairSum,←ih.2]
    simp only [relativeJet,paramDiff,_root_.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,Function.comp_apply,add_assoc]

end Ricci5.Kummer.Forms.IndependentMarking
