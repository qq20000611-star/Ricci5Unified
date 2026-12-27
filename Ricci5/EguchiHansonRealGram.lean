import Ricci5.EguchiHansonExhaustion
import Ricci5.KummerClosedKahlerForm
import Ricci5.KummerCoordinateBasis
import Ricci5.FirstKind

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The real Gram matrix of the uncut metric on the entire complex affine
chart, using the coordinate order Re s, Im s, Re k, Im k. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

abbrev R := CoordinateSpace 4
abbrev Mat := CoordinateMatrix 4
def coord : C2 ≃L[ℝ] R := RealCoordinates.components.toContinuousLinearEquiv
def ax (i : Fin 4) : R := Pi.single i (1:ℝ)

def frame (a : ℝ) (p : C2) : HermitianCoframe where
  first := LinearMap.fst ℂ ℂ ℂ
  second := verticalLinear p
  A := Q a p/(CapMetric.weight p.1)^2
  B := 1/(4*Q a p)

def realPair (H : HermitianCoframe) (u v : C2) : ℝ := (H.pair u v).re

def gram (a : ℝ) (x : R) : Mat := fun i j =>
  realPair (frame a (coord.symm x)) (coord.symm (ax i)) (coord.symm (ax j))

theorem frame_core {S : ℝ} (hS : 0<S) {p : C2} (hp : radiusSq p<S) (a : ℝ) :
    frame a p=metricFrame a S p := by
  have d : capD a S p=1 := (Radial.inner_model a hS hp).2
  have u : capQ a S p=Q a p := by
    rw [capQ,(Radial.inner_model a hS hp).1,radiusSq_square,add_comm]
    rfl
  rw [frame,metricFrame,d,u]

theorem frame_square (a : ℝ) (p v : C2) :
    (frame a p).square v=CapMetric.energy (Q a p) 1 p v := rfl

theorem frame_smooth (ha : 0<a) (u v : C2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => realPair (frame a p) u v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let S := radiusSq p+1
  have hs : 0<S := add_pos_of_nonneg_of_pos (radiusSq_nonneg _) zero_lt_one
  have h : radiusSq p<S := lt_add_one _
  have w : ContDiff ℝ (⊤ : ℕ∞) (fun y => realPair (metricFrame a S y) u v) :=
    Complex.reCLM.contDiff.comp ((chart_pair_smooth ha hs (.cap 0 false)).comp
      (f:=fun y => (y,u,v)) (contDiff_id.prodMk contDiff_const))
  exact (w.contDiffAt (x:=p)).congr_of_eventuallyEq
    (((isOpen_lt radiusSq_continuous continuous_const).eventually_mem h).mono
      fun y hy => congrArg (fun H => realPair H u v) (frame_core hs hy a))

theorem gram_smooth (ha : 0<a) (i j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => gram a y i j) :=
  (frame_smooth ha _ _).comp coord.symm.contDiff

theorem real_symm (H : HermitianCoframe) (u v : C2) : realPair H u v=realPair H v u := by
  simpa [realPair] using! congrArg Complex.re (H.hermitian u v)

theorem real_add (H : HermitianCoframe) (w u v : C2) :
    realPair H w (u+v)=realPair H w u + realPair H w v := by
  rw [realPair,H.add_right,Complex.add_re]; rfl

theorem real_mul (H : HermitianCoframe) (w u : C2) (t : ℝ) :
    realPair H w (t • u)=t * realPair H w u := by
  rw [realPair,← Complex.coe_smul, H.smul_right,Complex.re_ofReal_mul]
  rfl

def funPair (H : HermitianCoframe) (w : C2) : R →ₗ[ℝ] ℝ where
  toFun v := realPair H w (coord.symm v)
  map_add' x y := by rw [map_add,real_add]
  map_smul' t v := by rw [map_smul,real_mul]; rfl

theorem decomp (v : R) : ∑ j, v j • ax j=v := by
  funext i
  simp [Finset.sum_apply,ax,Pi.single_apply]

theorem expand (H : HermitianCoframe) (w : C2) (v : R) :
    ∑ j, v j * realPair H w (coord.symm (ax j))=realPair H w (coord.symm v) := by
  have e := congrArg (funPair H w) (decomp v)
  rw [map_sum] at e
  simp only [map_smul,smul_eq_mul] at e
  exact e

theorem gram_value (a : ℝ) (x u v : R) :
    u ⬝ᵥ (gram a x *ᵥ v) = realPair (frame a (coord.symm x)) (coord.symm u) (coord.symm v) := by
  let H := frame a (coord.symm x)
  rw [real_symm,← expand H (coord.symm v) u,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_symm,← expand H _ v,Matrix.mulVec,dotProduct]
  exact congrArg (u i * ·) (Finset.sum_congr rfl fun j _ => mul_comm _ _)

theorem gram_positive (ha : 0<a) (x : R) : (gram a x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    exact real_symm _ _ _
  · intro v hv
    rw [show star v=v by simp,gram_value,realPair,HermitianCoframe.diagonal,Complex.ofReal_re,
      frame_square]
    exact energy_positive (Q_pos ha _) (by norm_num) _ (by simpa using! hv)

theorem gram_regular (ha : 0<a) (x : R) : RegularAt (gram a) x :=
  ⟨Eventually.of_forall (gram_positive ha),
    fun i j => ((gram_smooth ha i j).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).contDiffAt⟩

end Ricci5.Kummer.EHMaximum.RealChart
