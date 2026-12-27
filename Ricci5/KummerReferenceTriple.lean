import Ricci5.KummerClosedKahlerForm
import Ricci5.KummerFramedSeed
import Ricci5.KummerExceptionalPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A primitive for every scalar combination of the three model two-forms.
The two complementary forms come from the holomorphic volume form including
its sign and factor 1/2 in the exceptional charts. -/
noncomputable section
open Function ContinuousAlternatingMap Set
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame

private def areaOp : C2 →L[ℝ] C2 →L[ℝ] ℂ :=
  let f := ContinuousLinearMap.fst ℝ ℂ ℂ
  let g := ContinuousLinearMap.snd ℝ ℂ ℂ
  let times := ContinuousLinearMap.mul ℝ ℂ
  ((ContinuousLinearMap.compL ℝ C2 ℂ ℂ).flip g).comp (times.comp f) -
    ((ContinuousLinearMap.compL ℝ C2 ℂ ℂ).flip f).comp (times.comp g)

private def factor : ChartIndex → ℂ
  | .window _ => 1
  | .cap _ side => if side then 1/2 else -(1/2)

private theorem factor_area (i : ChartIndex) (v w : C2) :
    factor i * area v w = i.areaForm v w := by cases i <;> simp [factor,ChartIndex.areaForm,chartForm]

private def coeff (e : ℍ) : ℂ →L[ℝ] ℝ := e.imJ • Complex.reCLM + e.imK • Complex.imCLM

private def canonicalOp (e : ℍ) (i : ChartIndex) : C2 →L[ℝ] C2 →L[ℝ] ℝ :=
  (1/2:ℝ) • ((ContinuousLinearMap.compL ℝ C2 ℂ ℝ)
    ((coeff e).comp (ContinuousLinearMap.mul ℝ ℂ (factor i)))).comp areaOp

private theorem canonicalOp_value (e : ℍ) (i : ChartIndex) (v w : C2) :
    canonicalOp e i v w = (e.imJ*(i.areaForm v w).re+e.imK*(i.areaForm v w).im)/2 := by
  change 1/2*(e.imJ*(factor i * area v w).re+e.imK*(factor i*area v w).im)=_
  rw [factor_area]
  ring

private theorem area_swap (i : ChartIndex) (v w : C2) : i.areaForm w v = -i.areaForm v w := by
  rw [←factor_area,←factor_area,show area w v = -area v w from by unfold area; ring,mul_neg]

def referenceOne (P : BackgroundScale) (i : ChartIndex) (e : ℍ) : One C2 ℝ :=
  fun x => e.imI • dc (P.potential i) x + canonicalOp e i x

theorem referenceOne_smooth (P : BackgroundScale) (i : ChartIndex) (e : ℍ) :
    ContDiff ℝ (⊤ : ℕ∞) (referenceOne P i e) := by
  unfold referenceOne
  have h := dc_smooth (P.potential_smooth i)
  exact (h.const_smul e.imI).add (canonicalOp e i).contDiff

theorem reference_closed (P : BackgroundScale) (i : ChartIndex) (e : ℍ) :
    extDeriv (dOne (referenceOne P i e))=0 :=
  funext fun _ => dOne_closed (referenceOne_smooth P i e).contDiffAt

theorem reference_value (P : BackgroundScale) (i : ChartIndex) (e : ℍ) (x v w : C2) :
    dOne (referenceOne P i e) x ![v,w] =
      e.imI*((chartFrame P.a P.S i x).pair v w).im +
      e.imJ*(i.areaForm v w).re + e.imK*(i.areaForm v w).im := by
  have h := (dc_smooth (P.potential_smooth i)).differentiable (by norm_num) x
  have hd := (h.hasFDerivAt.const_smul e.imI).add (canonicalOp e i).hasFDerivAt
  have hK := fundamental_in_chart P i x v w
  rw [dOne_apply h] at hK
  rw [dOne_apply ((referenceOne_smooth P i e).differentiable (by norm_num) x),
    show fderiv ℝ (referenceOne P i e) x = _ from hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    canonicalOp_value,area_swap i v w,Complex.neg_re,Complex.neg_im]
  linear_combination e.imI*hK

/-- Hermitian and holomorphic pieces on the tangent space of the resolved K3. -/
def canonical (P : BackgroundScale) (y : Resolved) (v w : SurfaceTangent y) : ℂ :=
  let F := P.frame y
  F.index.areaForm (F.components v) (F.components w)

theorem canonical_in_frame (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (v w : SurfaceTangent y) :
    canonical P y v w = F.index.areaForm (F.components v) (F.components w) := by
  let G := P.frame y
  change G.index.areaForm (G.components v) (G.components w)=_
  rw [F.components_change G v,F.components_change G w]
  exact @atlas_area_compatible _ F.index G.index ⟨F.parameter⟩ ⟨G.parameter⟩ _ _
    (F.at_point.trans G.at_point.symm) _ _

def reference (P : BackgroundScale) (e : ℍ) (y : Resolved) (v w : SurfaceTangent y) : ℝ :=
  e.imI*(P.metric y v w).im + e.imJ*(canonical P y v w).re + e.imK*(canonical P y v w).im

theorem reference_chart (P : BackgroundScale) (i : ChartIndex) (p : i.domain)
    (hp : i.param p∈i.active P.S) (e : ℍ) (v w : C2) :
    reference P e (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm w) =
      dOne (referenceOne P i e) p.val ![v,w] := by
  rw [reference,P.metric_chart_coordinates i p hp v w,canonical_in_frame P (i.atParam p),reference_value]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Changing the orthonormal frame of the triple rotates its exceptional period. -/
theorem conjugate_first (q e : ℍ) : (star q*e*q).imI =
    e.imI*(q*imaginary 1 0 0*star q).imI+
    e.imJ*(q*imaginary 1 0 0*star q).imJ+e.imK*(q*imaginary 1 0 0*star q).imK := by
  simp [imaginary,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  ring

def component (i : Fin 3) : ℍ := imaginary (if i=0 then 1 else 0)
  (if i=1 then 1 else 0) (if i=2 then 1 else 0)

theorem frame_component {p : Period} (hh : 0<horizontal p) (i : Fin 3) :
    (star (PeriodFrame.lift p)*component i*PeriodFrame.lift p).imI=p i/magnitude p := by
  rw [conjugate_first,lift_carries hh]
  fin_cases i <;> simp [component,imaginary]

end Ricci5.Kummer.Forms
