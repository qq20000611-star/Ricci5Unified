import Ricci5.KummerAxialReference
import Mathlib.MeasureTheory.Integral.Prod

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A constant material cut is an actual product of the circle with a
Kummer disk. The product integral is spelled out on this reference
manifold, including its lateral face. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry

theorem smoothConstant (a : Cut) : SmoothCut (fun _ => a) := contMDiff_const

def referenceProduct (b : Tip) (a : Cut) :
    AxialTruncation b (fun _ => a) (smoothConstant a) ≃ₜ Circle × disk b a where
  toFun x := (x.val.2,⟨x.val.1.val,(axialDisk_mem b _ x.val).mp x.property⟩)
  invFun p :=
    let y : capOpen b := ⟨p.2.val,((disk_iff_capHeight b a _).mp p.2.property).1⟩
    ⟨(y,p.1),(axialDisk_mem b _ (y,p.1)).mpr p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := ((((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk continuous_fst).subtype_mk _)

private local instance (b : Tip) (a : Cut) : MeasurableSpace (AxialTruncation b (fun _ => a) (smoothConstant a)) := borel _
private local instance (b : Tip) (a : Cut) : BorelSpace (AxialTruncation b (fun _ => a) (smoothConstant a)) := ⟨rfl⟩
private local instance : MeasurableSpace Circle := borel _
private local instance : BorelSpace Circle := ⟨rfl⟩
private local instance : MeasurableSpace Resolved := borel _
private local instance : BorelSpace Resolved := ⟨rfl⟩

def referenceProductMeasure (b : Tip) (a : Cut) (μ : Measure Circle) (ν : Measure (disk b a)) :=
  Measure.map (referenceProduct b a).symm (μ.prod ν)

theorem reference_integral_eq_iterated (b : Tip) (a : Cut) (μ : Measure Circle) (ν : Measure (disk b a))
    [SFinite μ] [SFinite ν] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : AxialTruncation b (fun _ => a) (smoothConstant a) → F)
    (hf : Integrable f (referenceProductMeasure b a μ ν)) :
    ∫ p, f p ∂referenceProductMeasure b a μ ν =
      ∫ z, ∫ y, f ((referenceProduct b a).symm (z,y)) ∂ν ∂μ := by
  let e := (referenceProduct b a).symm
  have hm : Measurable e := e.continuous.measurable
  have hi : Integrable (f ∘ e) (μ.prod ν) :=
    (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp hf
  calc
    _ = ∫ p, f (e p) ∂μ.prod ν := integral_map hm.aemeasurable hf.aestronglyMeasurable
    _ = _ := integral_prod _ hi

end Ricci5.Kummer.MovingDisk
