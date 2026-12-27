import Ricci5.KummerDiskRegularValue

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Actual K3 tangent chart over either affine cap. -/
noncomputable section
namespace Ricci5.Kummer.CapFrame
open CanonicalForm

def chartFrameAt (b : Tip) (s : Bool) {y : Resolved} (h : y∈chartSet b s) : SurfaceFrame y :=
  ⟨.cap b s,affineChart b s ⟨y,h⟩,congrArg Subtype.val ((affineChart b s).symm_apply_apply ⟨y,h⟩)⟩

end Ricci5.Kummer.CapFrame
