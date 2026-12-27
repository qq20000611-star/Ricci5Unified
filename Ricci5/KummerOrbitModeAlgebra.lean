import Ricci5.KummerOrbitSurfaceQuaternion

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
variable {B : ChartTriple} {U : Two}

def WedgeNormal (B : ChartTriple) (U : Two) : Prop := ∀ i, formPfCross (B i) U = 0

def normalRaise (B : ChartTriple) (U : Two) : Module.End ℝ C2 :=
  (quatField B 0).comp (ratioField (B 0) U)

def modeEnd (B : ChartTriple) (U : Two) (j : Fin 3) : Module.End ℝ C2 :=
  (normalRaise B U).comp (quatField B j)

def modePair (B : ChartTriple) (U : Two) (j : Fin 3) (x y : C2) :=
  tripleMetric B (modeEnd B U j x) y

theorem normalRaise_pair (h : UnitWedge B) (s : wedgeSign B = 1) (U : Two) (x y : C2) :
    tripleMetric B (normalRaise B U x) y = twoSlot U x y := by
  rw [normalRaise,LinearMap.comp_apply,h.quatField_eq,h.fundamental,s,one_mul,
    ratioField,dite_eq_left h.pos.ne']
  exact DFunLike.congr_fun (slotRatio_slot (B 0) U h.pos.ne' x) y

theorem normalRaise_comm (h : UnitWedge B) (n : WedgeNormal B U) (j : Fin 3) (x : C2) :
    normalRaise B U (quatField B j x) = quatField B j (normalRaise B U x) := by
  let L := slotRatio (B 0) U h.pos.ne'
  have a (v) : L (h.first v) = -h.first (L v) :=
    slotRatio_anti _ _ _ _ (n 0) (h.orth 0 1 (by decide))
      ((cross_commute _ _).trans (n 1)) v
  have b (v) : L (h.second v) = -h.second (L v) :=
    slotRatio_anti _ _ _ _ (n 0) (h.orth 0 2 (by decide))
      ((cross_commute _ _).trans (n 2)) v
  rw [normalRaise,h.quatField_eq,ratioField,dite_eq_left h.pos.ne']
  change h.first (h.second (L (h.quat j x))) = h.quat j (h.first (h.second (L x)))
  fin_cases j
  · change h.first (h.second (L (h.first (h.second x)))) = _
    rw [a,b,map_neg h.first,neg_neg]
    rfl
  · change h.first (h.second (L (h.second x))) = h.second (h.first (h.second (L x)))
    rw [b,map_neg,h.second_sq,neg_neg,h.anti (L x),map_neg,h.second_sq,neg_neg]
  · change h.first (h.second (L (-h.first x))) = -h.first (h.first (h.second (L x)))
    rw [map_neg,a,neg_neg,h.anti,h.first_sq,map_neg,neg_neg,h.first_sq,neg_neg]

theorem modePair_eval (h : UnitWedge B) (s : wedgeSign B = 1) (U : Two)
    (j : Fin 3) (x y : C2) : modePair B U j x y = U ![quatField B j x,y] :=
  normalRaise_pair h s U _ _

theorem modePair_symmetric (h : UnitWedge B) (s : wedgeSign B = 1) (n : WedgeNormal B U)
    (j : Fin 3) (x y : C2) : modePair B U j x y = modePair B U j y x := by
  have sk (v w) : tripleMetric B (quatField B j v) w = -tripleMetric B (quatField B j w) v := by
    rw [h.quatField_eq,h.fundamental,h.fundamental,s,one_mul,one_mul]
    exact twoEvaluation_skew _ _ _
  unfold modePair modeEnd
  rw [LinearMap.comp_apply,LinearMap.comp_apply,normalRaise_comm h n j x,sk,
    h.symmetric,normalRaise_pair h s,normalRaise_pair h s,slot_skew U x,neg_neg]

theorem trace_of_anti (T L : Module.End ℝ C2) (sq : ∀ x, T (T x) = -x)
    (anti : ∀ x, L (T x) = -T (L x)) : LinearMap.trace ℝ C2 L = 0 := by
  have a : T * (L * T) = L := by
    apply LinearMap.ext
    intro x
    change T (L (T x)) = L x
    rw [anti,map_neg,sq,neg_neg]
  have b : (L * T) * T = -L := by
    apply LinearMap.ext
    intro x
    change L (T (T x)) = -L x
    rw [sq,map_neg]
  have eq := LinearMap.trace_mul_comm ℝ T (L*T)
  rw [a,b,map_neg] at eq
  linarith

theorem modeEnd_trace (h : UnitWedge B) (n : WedgeNormal B U) (j : Fin 3) :
    LinearMap.trace ℝ C2 (modeEnd B U j) = 0 := by
  have a (v) : quatField B 0 (quatField B 1 v) = -quatField B 1 (quatField B 0 v) := by
    rw [h.quatField_eq,(h.quat_mul _).1,(h.quat_mul _).2,neg_neg]
  have b (v) : quatField B 2 (quatField B 0 v) = -quatField B 0 (quatField B 2 v) := by
    rw [h.quatField_eq,←(h.quat_mul (h.quat 0 v)).1,(h.quat_mul v).2,map_neg]
  have sq (k v) : quatField B k (quatField B k v) = -v := by rw [h.quatField_eq,h.quat_sq]
  have step (k : Fin 3) (e : ∀ v, quatField B j (quatField B k v) =
      -quatField B k (quatField B j v)) : LinearMap.trace ℝ C2 (modeEnd B U j) = 0 := by
    apply trace_of_anti _ _ (sq k)
    intro v
    rw [modeEnd,LinearMap.comp_apply,LinearMap.comp_apply,e,map_neg,normalRaise_comm h n]
  fin_cases j
  · exact step 1 a
  · exact step 0 (fun v => by simp only [Fin.reduceFinMk,a,neg_neg])
  · exact step 0 b

end Ricci5.Kummer.Forms.IndependentMarking
