import Ricci5.KummerCliffCriterion
import Ricci5.KummerBoltFrameRegular

/-! # The unit affine metric in real coordinates -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
open Spatial (unit)
variable [FlatShape] {v w : Spin} {i j k : Fin 4} {p : C2} {x y : Space4}

def basis (i : Fin 4) : C2 := encode.symm (unit i)

theorem canonical (i : Fin 4) :
    basis i = ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)] i := by
  rw [← RealCoordinates.tangentBasis_val,RealCoordinates.tangentBasis,Module.Basis.map_apply,
    Pi.basisFun_apply]
  rfl

def model (v : Spin) (x : Space4) : Mat4 :=
  Matrix.of fun i j => Mark.affine v (encode.symm x) (basis i) (basis j)

theorem model_at (v : Spin) (x : Space4) (i j : Fin 4) :
    model v x i j = BoltFrame.metric v x (unit i) (unit j) := rfl

theorem realize (v : Spin) (x : Space4) : Spatial.form (model v x) = BoltFrame.metric v x := by
  apply Spatial.ext
  intro i
  apply Spatial.ext
  intro j
  exact Spatial.entry _ _ _

theorem definite (h : Mark.Band v) (x : Space4) : (model v x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,fun y d => ?_⟩
  · ext i j
    simpa [model] using Mark.affine_symm v (encode.symm x) (basis j) (basis i)
  rw [show star y = y by simp,← Spatial.apply,realize]
  exact BoltFrame.metric_positive h _ _ d

theorem regular (h : Mark.Band v) (x : Space4) : RegularAt (model v) x := by
  refine ⟨Eventually.of_forall (definite h),fun i j => ?_⟩
  have r := (BoltFrame.metric_smooth h).contDiffAt (x:=x)
  exact ((r.clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le (by simp)

theorem of_magnitude (e : magnitude v = magnitude w) : model v = model w := by
  funext x
  simp only [model,Mark.affine,e]

theorem even (v : Spin) (x : Space4) : model v (-x) = model v x := by
  simp only [model,map_neg,Mark.affine,verticalLinear,EHBolt.momentum,fibreSquare,
    CapMetric.weight,coefficient,Prod.fst_neg,Prod.snd_neg,Complex.normSq_neg,mul_neg,neg_mul,star_neg,neg_neg]

theorem normal (h : Mark.Band v) (i j k : Fin 4) :
    partialDeriv (fun y => model v y i j) k 0 = 0 := by
  apply even_zero ((regular h 0).smooth i j |>.differentiableAt (by norm_num))
  exact Eventually.of_forall fun r => by rw [neg_smul,even]

theorem flat_origin (h : Mark.Band v) (i j k : Fin 4) : firstKind (model v) 0 i j k = 0 := by
  simp [firstKind,normal h]

end Ricci5.Cliff
