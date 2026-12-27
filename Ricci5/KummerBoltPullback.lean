import Ricci5.KummerSphereStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Restrict a real one-form on the resolution to the actual exceptional sphere. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Hopf

theorem bolt_overlap (b : Tip) (s : Bool) {z : ℂ} (hz : z ≠ 0) :
    exceptionalLine b (!s) (invPlane z) = exceptionalLine b s z := by
  have eq : fromSlope z⁻¹ = swapRay (fromSlope z) := by
    have l := vector_on_line z z⁻¹
    have r := vector_on_line 1 z
    rw [inv_mul_cancel₀ hz,vector_swap 1 z] at l
    rw [mul_one] at r
    rw [r,swapRay_smul,mass_pair,mass_pair,add_comm (Complex.normSq 1)] at l
    exact smul_right_injective Ray (show Complex.normSq z + Complex.normSq 1 ≠ 0 by
      rw [Complex.normSq_one]; linarith [Complex.normSq_nonneg z]) l.symm
  have e : orient (!s) (fromSlope (invPlane z)) = orient s (fromSlope z) := by
    rw [invPlane,eq]
    cases s
    · exact swapRay_swap _
    · rfl
  apply Subtype.ext
  apply Prod.ext
  · exact (exceptionalLine_blowdown b _ _).trans (exceptionalLine_blowdown b _ _).symm
  · funext c
    change (if c=b then orient (!s) (fromSlope (invPlane z)) else 0) =
      (if c=b then orient s (fromSlope z) else 0)
    rw [e]

def boltInc : ℂ →L[ℝ] C2 := (ContinuousLinearMap.id ℝ ℂ).prod 0

def boltOne (a : RealCovector) (b : Tip) (s : Bool) : One ℂ ℝ :=
  pullOne boltInc (covChart a (.cap b s))

theorem boltOne_smooth {a : RealCovector} (ha : SmoothCovector a) (b : Tip) (s : Bool) :
    ContDiff ℝ ∞ (boltOne a b s) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact pullOne_smoothAt boltInc.contDiff.contDiffAt
    (ha ((ChartIndex.cap b s).atParam (boltParameter z)))

theorem boltOne_overlap (a : RealCovector) (b : Tip) (s : Bool) {z : ℂ} (hz : z ≠ 0) :
    boltOne a b s z = pullOne invPlane (boltOne a b (!s)) z := by
  let i := ChartIndex.cap b s
  let j := ChartIndex.cap b (!s)
  let F := i.atParam (boltParameter z)
  let G : SurfaceFrame (exceptionalLine b s z) :=
    ⟨j,boltParameter (invPlane z),bolt_overlap b s hz⟩
  let T := G.chart ∘ F.chart.symm
  let : Nonempty i.domain := ⟨boltParameter z⟩
  let : Nonempty j.domain := ⟨boltParameter z⟩
  have e : T ∘ boltInc =ᶠ[𝓝 z] boltInc ∘ invPlane := by
    filter_upwards [eventually_ne_nhds hz] with x hx
    change j.chart (i.chart.symm (boltParameter x).val) = (boltParameter (invPlane x)).val
    rw [i.chart_symm_param]
    change j.chart (exceptionalLine b s x) = _
    rw [←bolt_overlap b s hx]
    exact j.chart_param (boltParameter _)
  have de := e.fderiv_eq (𝕜:=ℝ)
  have ht : DifferentiableAt ℝ T (boltInc z) :=
    ((RadialHodge.chart_change_hol F G).restrict_scalars ℝ).differentiableAt (by simp)
  rw [fderiv_comp z ht boltInc.differentiableAt,
    fderiv_comp z boltInc.differentiableAt ((plane_inv_smooth hz).differentiableAt (by simp)),
    boltInc.fderiv,boltInc.fderiv] at de
  have cov : covChart a i (boltInc z) =
      (covChart a j (T (boltInc z))).comp (fderiv ℝ T (boltInc z)) :=
    (covChart_pull a F G).eq_of_nhds
  rw [show T (boltInc z) = boltInc (invPlane z) from e.eq_of_nhds] at cov
  unfold boltOne pullOne
  rw [boltInc.fderiv,boltInc.fderiv,cov,ContinuousLinearMap.comp_assoc,de,
    ContinuousLinearMap.comp_assoc]

theorem bolt_stokes {a : RealCovector} (ha : SmoothCovector a) (b : Tip) (s : Bool) :
    Integrable (planeCurl (boltOne a b s)) ∧ (∫ z, planeCurl (boltOne a b s) z) = 0 :=
  sphere_stokes (boltOne_smooth ha b s) (boltOne_smooth ha b (!s))
    (fun _ hz => boltOne_overlap a b s hz)

end Ricci5.Kummer.Forms.IndependentMarking
