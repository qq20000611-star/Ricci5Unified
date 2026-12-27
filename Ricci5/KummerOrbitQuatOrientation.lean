import Ricci5.KummerOrbitQuatExterior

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
open scoped Matrix.Norms.Operator

def orientationValue (B : ChartTriple) :=
  wedgeBracket (B 0) (twoSlot (B 1) (1,0)) (twoSlot (B 2) (1,0))

theorem orientationValue_cont : Continuous orientationValue := by
  have rd (j : Fin 3) (v w : C2) : Continuous (fun B : ChartTriple => B j ![v,w]) :=
    (frameRead j v w).continuous
  have sl (A : Two) (v w : C2) : twoSlot A v w = A ![v,w] := rfl
  unfold orientationValue
  simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
    simpleTwo_eval,sl]
  repeat' first | apply Continuous.add | apply Continuous.mul | apply Continuous.sub |
    apply Continuous.neg | exact rd _ _ _

def windowSeed (N : IndependentMarking) : Mat →ₗ[ℝ] ChartTriple where
  toFun A j := N.markedPlane (.window 0) 0 (A j)
  map_add' := by
    intro A B
    funext j
    exact map_add (N.markedPlane (.window 0) 0) (A j) (B j)
  map_smul' := by
    intro c A
    funext j
    exact map_smul (N.markedPlane (.window 0) 0) c (A j)

theorem windowSeed_eq (N M : IndependentMarking) (w : Torus) (v : C2) (A : Mat) (j : Fin 3) :
    N.windowSeed A j = M.markedTest (axis (A j)) (.window w) v := by
  exact (N.plane_value (.window 0) 0 (A j)).trans (flat_marked N M 0 w 0 v _)

theorem windowSeed_apply (N : IndependentMarking) (A : Mat) (j : Fin 3) (v w : C2) :
    N.windowSeed A j ![v,w] =
      A j 0 * (star v.1*w.1 + star v.2*w.2).im +
      A j 1 * (area v w).re + A j 2 * (area v w).im := by
  let e := axis (A j)
  let i := ChartIndex.window 0
  have eq : N.markedTest e i 0 ![v,w] =
        dOne (referenceOne (N.tip (index i)).scale i e) 0 ![v,w] :=
    bundled_apply ((N.tip (index i)).field_exact e i 0) _ _
  rw [windowSeed_eq N N 0 0,eq,reference_value]
  simp only [i,e,axis,imaginary,chartFrame,euclideanFrame,HermitianCoframe.pair,
    LinearMap.fst_apply,LinearMap.snd_apply,Complex.ofReal_one,one_mul,ChartIndex.areaForm]

theorem windowSeed_orientation (N : IndependentMarking) :
    orientationValue (N.windowSeed 1) = 1 := by
  have sl (A : Two) (v w : C2) : twoSlot A v w = A ![v,w] := rfl
  norm_num [orientationValue,wedgeBracket_eval,formPfCross,formPf,pf,
    ContinuousAlternatingMap.add_apply,simpleTwo_eval,sl,windowSeed_apply,
    oriented,area,Matrix.one_apply,Complex.star_def]

theorem orientation_sign {B : ChartTriple} (h : UnitWedge B) (p : 0 < orientationValue B) :
    wedgeSign B = 1 := by
  unfold wedgeSign
  split
  · rfl
  · exact False.elim (by rename_i hn; exact hn (div_pos p h.pos))

theorem positive_margin {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E × F → ℝ) (x : E) (c : Continuous f) (e : 0 < f (x,0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : E) (X : F), ‖A-x‖ < δ → ‖X‖ < δ → 0 < f (A,X) := by
  obtain ⟨δ,dp,bd⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt (x:=(x,0)).eventually (lt_mem_nhds e))
  refine ⟨δ,dp,?_⟩
  intro A X ha hx
  apply bd
  rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_zero_right]
  exact ⟨ha,hx⟩

theorem orientation_margin (N : IndependentMarking) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : Mat) (X : ChartTriple), ‖A-1‖ < δ → ‖X‖ < δ →
      0 < orientationValue (N.windowSeed A + X) := by
  refine positive_margin (fun p : Mat × ChartTriple => orientationValue (N.windowSeed p.1 + p.2))
    1 ?_ ?_
  · exact orientationValue_cont.comp ((N.windowSeed.continuous_of_finiteDimensional.comp
      continuous_fst).add continuous_snd)
  · simp only [add_zero,windowSeed_orientation,zero_lt_one]

end Ricci5.Kummer.Forms.IndependentMarking
