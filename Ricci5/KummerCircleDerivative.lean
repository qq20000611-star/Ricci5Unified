import Ricci5.KummerReferenceProduct
import Ricci5.KummerAxialRadialEquiv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual smooth angular derivative on a constant reference cap.
The circle rotates while the point of the Kummer disk stays fixed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter Bundle Manifold
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry

abbrev ConstantCap (b : Tip) (a : Cut) := AxialTruncation b (fun _ => a) (smoothConstant a)

def axialRotation (b : Tip) (a : Cut) (p : ℝ × ConstantCap b a) : ConstantCap b a :=
  let v : AxialPatch b := (p.2.val.1,Circle.exp p.1*p.2.val.2)
  ⟨v,(axialDisk_mem b (fun _ => a) v).mpr
    ((axialDisk_mem b (fun _ => a) p.2.val).mp p.2.property)⟩

@[simp] theorem axialRotation_zero (b : Tip) (a : Cut) (x : ConstantCap b a) : axialRotation b a (0,x)=x := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · simp [axialRotation]

theorem axialRotation_smooth (b : Tip) (a : Cut) :
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ 5)) (𝓡∂ 5) ∞ (axialRotation b a) := by
  apply smooth_lift_sublevel b (smoothConstant a)
  have incl := (axialInclusion_smooth b _ (smoothConstant a)).comp (contMDiff_snd (I:=𝓘(ℝ,ℝ)) (M:=ℝ) (J:=𝓡∂ 5) (N:=ConstantCap b a))
  exact (contMDiff_fst.comp incl).prodMk ((contMDiff_circleExp.comp contMDiff_fst).mul (contMDiff_snd.comp incl))

def angularField (b : Tip) (a : Cut) :
    Cₛ^∞⟮𝓡∂ 5; EuclideanSpace ℝ (Fin 5), (TangentSpace (𝓡∂ 5) : ConstantCap b a → Type _)⟯ where
  toFun x := mfderiv ((𝓘(ℝ,ℝ)).prod (𝓡∂ 5)) (𝓡∂ 5) (axialRotation b a) (0,x) ((1:ℝ),0)
  contMDiff_toFun := by
    have seed : ContMDiff (𝓡∂ 5) (((𝓘(ℝ,ℝ)).prod (𝓡∂ 5)).tangent) ∞
        (fun x : ConstantCap b a => (⟨(0,x),((1:ℝ),0)⟩ :
            TangentBundle ((𝓘(ℝ,ℝ)).prod (𝓡∂ 5)) (ℝ × ConstantCap b a))) :=
      contMDiff_equivTangentBundleProd_symm.comp
        ((contMDiff_const (c:=(⟨0,(1:ℝ)⟩:TangentBundle 𝓘(ℝ,ℝ) ℝ))).prodMk
          (contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 5) : ConstantCap b a → Type _)))
    have field := ((axialRotation_smooth b a).contMDiff_tangentMap (m:=∞) (by simp)).comp seed
    apply field.congr
    intro x
    change (⟨x,_⟩ : TangentBundle (𝓡∂ 5) (ConstantCap b a))=⟨axialRotation b a (0,x),_⟩
    exact Bundle.TotalSpace.ext (axialRotation_zero b a x).symm (by rfl)

theorem axialRotation_fibre (b : Tip) (a : Cut) (t : ℝ) (x : ConstantCap b a) :
    fibrePoint b _ (smoothConstant a) (axialRotation b a (t,x))=fibrePoint b _ (smoothConstant a) x := rfl

theorem axialRotation_base (b : Tip) (a : Cut) (t : ℝ) (x : ConstantCap b a) :
    basePoint b _ (smoothConstant a) (axialRotation b a (t,x))=Circle.exp t*basePoint b _ (smoothConstant a) x := rfl

end Ricci5.Kummer.MovingDisk
