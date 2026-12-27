import Ricci5.KummerCapSmoothFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The two affine caps yield a single real linear trivialization of the
K3 tangent on the whole disk. Horizontal covariant two-tensors can be
recovered from their coefficients even directly on the exceptional sphere. -/
set_option maxHeartbeats 4500000
noncomputable section
open Set Function
open scoped Manifold
namespace Ricci5.Kummer.CapFrame
open CanonicalForm CapMetric MovingDisk RealGeometry

private theorem has_side (b : Tip) {y : Resolved} (hy : y∈capOpen b) : ∃ s, y∈chartSet b s := by
  rcases hy with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

def capComplexFrame (b : Tip) {y : Resolved} (hy : y∈capOpen b) : SurfaceTangent y ≃L[ℂ] C2 :=
  fibreFrame b (has_side b hy).choose (has_side b hy).choose_spec

theorem capComplexFrame_on_chart (b : Tip) {y : Resolved} (hy : y∈capOpen b) (s : Bool)
    (hs : y∈chartSet b s) : capComplexFrame b hy=fibreFrame b s hs :=
  fibreFrame_agree b _ _ _ _

def capRealFrame (b : Tip) {y : Resolved} (hy : y∈capOpen b) :
    TangentSpace realModel y ≃L[ℝ] C2 :=
  let F := capComplexFrame b hy
  (complexTangent y).trans (ContinuousLinearEquiv.equivOfInverse
    (F.toContinuousLinearMap.restrictScalars ℝ) (F.symm.toContinuousLinearMap.restrictScalars ℝ)
    (fun v => F.symm_apply_apply v) (fun v => F.apply_symm_apply v))

theorem capRealFrame_on_chart (b : Tip) {y : Resolved} (hy : y∈capOpen b) (s : Bool)
    (hs : y∈chartSet b s) (v : TangentSpace realModel y) :
    capRealFrame b hy v=linearFrame s (chartFrameAt b s hs).parameter.val (realFrame (chartFrameAt b s hs) v) := by
  change capComplexFrame b hy (complexTangent y v)=_
  rw [capComplexFrame_on_chart b hy s hs]
  change linearFrame s _ ((chartFrameAt b s hs).components (complexTangent y v))=_
  rw [complexTangent_in_chart]

abbrev CovTwo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

def transportCovTwo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (K : CovTwo E) : CovTwo F :=
  ((ContinuousLinearMap.compL ℝ F E ℝ).flip e.symm.toContinuousLinearMap).comp
    (K.comp e.symm.toContinuousLinearMap)

theorem transportCovTwo_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (K : CovTwo E) (u v : F) :
    transportCovTwo e K u v=K (e.symm u) (e.symm v) := rfl

def tensorFrame {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : E ≃L[ℝ] F) : CovTwo E ≃ₗ[ℝ] CovTwo F where
  toFun := transportCovTwo e
  invFun := transportCovTwo e.symm
  left_inv K := by ext u v; simp [transportCovTwo_apply]
  right_inv K := by ext u v; simp [transportCovTwo_apply]
  map_add' K L := by ext u v; rfl
  map_smul' a K := by ext u v; rfl

private local instance (y : Resolved) : NormedAddCommGroup (TangentSpace realModel y) :=
  inferInstanceAs (NormedAddCommGroup R4)

private local instance (y : Resolved) : NormedSpace ℝ (TangentSpace realModel y) :=
  inferInstanceAs (NormedSpace ℝ R4)

def capHorizontalTensorFrame (b : Tip) {y : Resolved} (hy : y∈capOpen b) :
    CovTwo (TangentSpace realModel y) ≃ₗ[ℝ] CovTwo C2 := tensorFrame (capRealFrame b hy)

theorem capTensor_symmetric_iff (b : Tip) {y : Resolved} (hy : y∈capOpen b)
    (K : CovTwo (TangentSpace realModel y)) :
    (∀ u v, capHorizontalTensorFrame b hy K u v=capHorizontalTensorFrame b hy K v u) ↔ ∀ u v, K u v=K v u := by
  constructor
  · intro sym u v
    let e := capRealFrame b hy
    simpa [capHorizontalTensorFrame,tensorFrame,transportCovTwo_apply,e] using sym (e u) (e v)
  · intro sym u v
    exact sym _ _

end Ricci5.Kummer.CapFrame
