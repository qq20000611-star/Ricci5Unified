import Ricci5.KummerAtlasTensors
import Ricci5.KummerTangentFrames

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The nowhere vanishing holomorphic two-form on the tangent spaces of the
resolved surface. Its coefficient is constant in every geometric chart. -/
noncomputable section
open Set Function
open scoped Manifold
namespace Ricci5.Kummer
open CanonicalForm

def ChartIndex.atParam (i : ChartIndex) (p : i.domain) : SurfaceFrame (i.param p) := ⟨i,p,rfl⟩

theorem surfaceFrame_nonempty (y : Resolved) : Nonempty (SurfaceFrame y) := by
  rcases two_kinds_of_charts y with ⟨t,p,rfl⟩|⟨b,s,p,rfl⟩
  · exact ⟨(ChartIndex.window t).atParam p⟩
  · exact ⟨(ChartIndex.cap b s).atParam p⟩

def SurfaceFrame.areaValue {y : Resolved} (F : SurfaceFrame y) (v w : SurfaceTangent y) : ℂ :=
  F.index.areaForm (F.components v) (F.components w)

theorem SurfaceFrame.sameArea {y : Resolved} (F G : SurfaceFrame y) (v w : SurfaceTangent y) :
    G.areaValue v w=F.areaValue v w := by
  unfold areaValue
  rw [F.components_change G v,F.components_change G w]
  exact @atlas_area_compatible _ F.index G.index ⟨F.parameter⟩ ⟨G.parameter⟩ _ _
    (F.at_point.trans G.at_point.symm) _ _

def surfaceArea (y : Resolved) (v w : SurfaceTangent y) : ℂ :=
  (Classical.choice (surfaceFrame_nonempty y)).areaValue v w

theorem surfaceArea_in_frame {y : Resolved} (F : SurfaceFrame y) (v w : SurfaceTangent y) :
    surfaceArea y v w=F.index.areaForm (F.components v) (F.components w) :=
  F.sameArea _ v w

def ChartIndex.areaCoefficient : ChartIndex → ℂ
  | window _ => 1
  | cap _ s => if s then 1/2 else -(1/2)

theorem ChartIndex.area_formula (i : ChartIndex) (v w : C2) :
    i.areaForm v w=i.areaCoefficient*area v w := by cases i <;> simp [areaCoefficient,areaForm,chartForm]

theorem surfaceArea_chart_coordinates (i : ChartIndex) (p : i.domain) (v w : C2) :
    surfaceArea (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm w)=
      i.areaCoefficient*area v w := by
  rw [surfaceArea_in_frame (i.atParam p)]
  simp [ChartIndex.atParam,ChartIndex.area_formula]

theorem surfaceArea_alternating (y : Resolved) (u v w : SurfaceTangent y) (c : ℂ) :
    surfaceArea y u (v+w)=surfaceArea y u v+surfaceArea y u w ∧
    surfaceArea y u (c • v)=c*surfaceArea y u v ∧ surfaceArea y v u = -surfaceArea y u v := by
  let F := Classical.choice (surfaceFrame_nonempty y)
  simp only [surfaceArea_in_frame F,ChartIndex.area_formula,map_add,map_smul,area,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor
  · ring
  constructor <;> ring

theorem surfaceArea_nowhere_zero (y : Resolved) : ∃ v w, surfaceArea y v w≠0 := by
  let F := Classical.choice (surfaceFrame_nonempty y)
  refine ⟨F.components.symm (1,0),F.components.symm (0,1),?_⟩
  rw [surfaceArea_in_frame F]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  cases F.index with
  | window => norm_num [ChartIndex.areaForm,area]
  | cap => exact chart_form_nonzero _

theorem surfaceArea_shift (b : Tip) (y : Resolved) (v w : SurfaceTangent y) :
    surfaceArea (resolvedShift b y) (mfderiv complexModel complexModel (resolvedShift b) y v)
      (mfderiv complexModel complexModel (resolvedShift b) y w)=surfaceArea y v w := by
  let F := Classical.choice (surfaceFrame_nonempty y)
  rw [surfaceArea_in_frame (F.shift b),surfaceArea_in_frame F,F.shifted_components,F.shifted_components]
  have he (i : ChartIndex) : (i.shifted b).areaForm=i.areaForm := by cases i <;> rfl
  exact congrFun (congrFun (he _) _) _

end Ricci5.Kummer
