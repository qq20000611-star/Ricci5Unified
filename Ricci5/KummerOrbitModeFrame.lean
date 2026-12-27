import Ricci5.KummerOrbitModeDerivative
import Ricci5.KummerPeriodClosedTest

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
open QuatCalc
namespace Mode
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric
open Ricci5.PeriodMoments.PeriodForm

variable {B : C2 → ChartTriple} {p x : C2}

def axes (B : C2 → ChartTriple) (p x : C2) : Fin 4 → C2 :=
  ![x,-patchOp B 0 p x,-patchOp B 1 p x,-patchOp B 2 p x]

theorem unit_exists (h : QuaternionPatch B p) : ∃ x, patchMetric B p x x = 1 := by
  let v : C2 := (1,0)
  have e : 0 < patchMetric B p v v := h.positive v (by simp [v])
  refine ⟨(Real.sqrt (patchMetric B p v v))⁻¹ • v,?_⟩
  rw [map_smul (patchMetric B p),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ←mul_assoc,←mul_inv,←sq,Real.sq_sqrt e.le,inv_mul_cancel₀ e.ne']

theorem axes_gram (h : QuaternionPatch B p) (hx : patchMetric B p x x = 1) (i j : Fin 4) :
    patchMetric B p (axes B p x i) (axes B p x j) = (1:Mat4) i j := by
  let Q := fun k => patchOp B k p
  let g := patchMetric B p
  have sk (k v w) : g (Q k v) w = -g v (Q k w) := by
    have s : g v (Q k w) = g (Q k w) v := h.symmetric _ _
    rw [s]
    unfold g Q
    rw [h.fund,h.fund]
    exact twoEvaluation_skew _ _ _
  have a (k) : g (Q k x) x = 0 := by
    have e : g x (Q k x) = g (Q k x) x := h.symmetric _ _
    linarith only [e,sk k x x]
  have b (k) : g x (Q k x) = 0 := (h.symmetric _ _).trans (a k)
  have c (k l : Fin 3) : g (Q k x) (Q l x) = if k = l then 1 else 0 := by
    split
    · subst l; exact (h.isometry k x x).trans hx
    · rename_i ne
      have e : Q k (Q l x) = -Q l (Q k x) := quat_distinct_anti h.unit ne x
      have s : g (Q k x) (Q l x) = g (Q l x) (Q k x) := h.symmetric _ _
      have d := sk k x (Q l x)
      rw [e,map_neg,neg_neg] at d
      linarith only [d,s,sk l x (Q k x)]
  change g _ _ = _
  change g x x = 1 at hx
  change g (![x,-Q 0 x,-Q 1 x,-Q 2 x] i) (![x,-Q 0 x,-Q 1 x,-Q 2 x] j) = _
  fin_cases i <;> fin_cases j <;>
    simp [map_neg,LinearMap.neg_apply,a,b,c,hx]

theorem axes_independent (h : QuaternionPatch B p) (hx : patchMetric B p x x = 1) :
    LinearIndependent ℝ (axes B p x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have e := congrArg (patchMetric B p (axes B p x i)) hc
  simpa [map_sum,map_smul,axes_gram h hx,Matrix.one_apply] using e

theorem axes_span (h : QuaternionPatch B p) (hx : patchMetric B p x x = 1) :
    Submodule.span ℝ (Set.range (axes B p x)) = ⊤ := by
  apply (axes_independent h hx).span_eq_top_of_card_eq_finrank
  rw [components.finrank_eq];simp

def generator (j : Fin 3) : Mat4 := rightQuaternion (Pi.single j 1)

theorem axes_action (h : QuaternionPatch B p) (x : C2) (j : Fin 3) (i : Fin 4)
    (f : C2 → ℝ) (odd : ∀ v, f (-v) = -f v) :
    f (patchOp B j p (axes B p x i)) = ∑ l, generator j i l * f (axes B p x l) := by
  let Q := fun k => patchOp B k p
  have a : Q 0 (Q 1 x) = Q 2 x := (h.product x).1
  have b : Q 1 (Q 0 x) = -Q 2 x := (h.product x).2
  have c : Q 2 (Q 0 x) = Q 1 x := (h.cycle 0 x).2
  have d : Q 2 (Q 1 x) = -Q 0 x := (h.cycle 1 x).1
  have e : Q 0 (Q 2 x) = -Q 1 x := (h.cycle 2 x).1
  have g : Q 1 (Q 2 x) = Q 0 x := (h.cycle 2 x).2
  have s (k) : Q k (Q k x) = -x := h.square _ _
  let E := ![x,-Q 0 x,-Q 1 x,-Q 2 x]
  change f (Q j (E i)) = ∑ l, generator j i l * f (E l)
  fin_cases j <;> fin_cases i <;>
    simp [E,generator,rightQuaternion,Fin.sum_univ_four,a,b,c,d,e,g,s,odd]

def entries (E : Fin 4 → C2) (f : C2 → C2 → ℝ) : Mat4 := fun i j => f (E i) (E j)

theorem negative_entries (h : QuaternionPatch B p) (x : C2) (f : C2 → C2 → ℝ)
    (sk : ∀ v w, f v w = -f w v) (odd : ∀ v w, f (-v) w = -f v w)
    (rot : ∀ j v w, f (patchOp B j p v) w = f (patchOp B j p w) v) :
    ∃ u, entries (axes B p x) f = quaternionMatrix u := by
  let Q := fun k => patchOp B k p
  have a : f (Q 0 x) (Q 1 x) = f (Q 2 x) x := by
    rw [show Q 2 x = Q 0 (Q 1 x) from (h.product x).1.symm]
    exact rot 0 x _
  have b : f (Q 0 x) (Q 2 x) = -f (Q 1 x) x := by
    rw [←odd,show -Q 1 x = Q 0 (Q 2 x) from (h.cycle 2 x).1.symm]
    exact rot 0 x _
  have c : f (Q 1 x) (Q 2 x) = f (Q 0 x) x := by
    rw [show Q 0 x = Q 1 (Q 2 x) from (h.cycle 2 x).2.symm]
    exact rot 1 x _
  have self (v) : f v v = 0 := by linarith only [sk v v]
  have right (v w) : f v (-w) = -f v w := by rw [sk,odd,sk w v,neg_neg]
  have dx (i) : f x (Q i x) = -f (Q i x) x := sk _ _
  have ab := (sk (Q 1 x) (Q 0 x)).trans (congrArg Neg.neg a)
  have ac := (sk (Q 2 x) (Q 0 x)).trans (congrArg Neg.neg b)
  have bc := (sk (Q 2 x) (Q 1 x)).trans (congrArg Neg.neg c)
  refine ⟨fun i => -f (Q i x) x,?_⟩
  let E := ![x,-Q 0 x,-Q 1 x,-Q 2 x]
  change entries E f = _
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [entries,E,quaternionMatrix,odd,right,self,dx,a,b,c,ab,ac,bc]

end Mode
end Ricci5.Kummer.Forms.IndependentMarking
