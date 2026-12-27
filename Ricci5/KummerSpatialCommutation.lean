import Ricci5.KummerClassicalJet
import Ricci5.KummerJetOperator
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The commutator equation after the first spatial gain. Its right
hand side contains the derivative of the forcing and a row derivative
acting only on the original jet. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice
set_option synthInstance.maxSize 8192
local instance commJet1 : NormedAddCommGroup FullJet := inferInstance
local instance commJet2 : NormedSpace ℝ FullJet := inferInstance
local instance commJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance commJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

theorem direction_fderiv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} {x : E} (h : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x = fderiv ℝ (fderiv ℝ f) x v := by
  have d := ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have ev : HasFDerivAt (fun y => fderiv ℝ f y v) _ x :=
    (ContinuousLinearMap.apply ℝ Y v).hasFDerivAt.comp x d
  rw [ev.fderiv]
  ext w
  exact (h.isSymmSndFDerivAt (by norm_num)).eq w v

variable {u : E → E} {x : E}

theorem fullJet_direction (h : ContDiffAt ℝ 3 u x) (v : E) :
    fderiv ℝ (fullJet u) x v = fullJet (fun y => fderiv ℝ u y v) x := by
  have d := h.fderiv_right (m:=2) (by norm_num)
  have dd := d.fderiv_right (m:=1) (by norm_num)
  have jet := (h.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    ((d.differentiableAt (by norm_num)).hasFDerivAt.prodMk
      (dd.differentiableAt (by norm_num)).hasFDerivAt)
  have near : fderiv ℝ (fun y => fderiv ℝ u y v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ u) y v) := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    exact direction_fderiv (hy.of_le (by norm_num)) v
  have e : fderiv ℝ (fullJet u) x = _ := jet.fderiv
  rw [e]
  unfold fullJet
  rw [near.fderiv_eq,near.eq_of_nhds,direction_fderiv d v]
  rfl

set_option maxHeartbeats 1800000 in
theorem rough_direction {g : MetricField} {j : I} {f : E → ℝ}
    (reg : ∀ᶠ y in 𝓝 x, RegularAt g y)
    (h : ContDiffAt ℝ 3 u x) (dA : DifferentiableAt ℝ (roughCLM g 1 j) x)
    (eq : ∀ᶠ y in 𝓝 x, roughOne g u y j = f y) (v : E) :
    roughOne g (fun y => fderiv ℝ u y v) x j =
      fderiv ℝ f x v - fderiv ℝ (roughCLM g 1 j) x v (fullJet u x) := by
  have d := h.fderiv_right (m:=2) (by norm_num)
  have dd := d.fderiv_right (m:=1) (by norm_num)
  have jet : DifferentiableAt ℝ (fullJet u) x :=
    (h.differentiableAt (by norm_num)).prodMk
      ((d.differentiableAt (by norm_num)).prodMk (dd.differentiableAt (by norm_num)))
  have e : (fun y => roughCLM g 1 j y (fullJet u y)) =ᶠ[𝓝 x] f := by
    filter_upwards [reg,h.eventually (by norm_num),eq] with y gy hy ey
    rw [roughCLM_apply gy (hy.of_le (by norm_num)),one_mul,ey]
  have val := DFunLike.congr_fun
    ((dA.hasFDerivAt.clm_apply jet.hasFDerivAt).fderiv.symm.trans (e.fderiv_eq (𝕜:=ℝ))) v
  have dv : ContDiffAt ℝ 2 (fun y => fderiv ℝ u y v) x := d.clm_apply contDiffAt_const
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    fullJet_direction h,roughCLM_apply reg.self_of_nhds dv,one_mul] at val
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using val)

end Ricci5.Kummer.Schauder.SecondOrder
