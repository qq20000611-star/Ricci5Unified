import Ricci5.KummerOrbitPrescribedGeometry

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


theorem cap_wedge_formula (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (b : Tip) (u : Bool) (q : affineDomain) :
    let P := (M.tip b).scale
    M.wedgeDensity (chartParam b u q) = raw (capD P.a P.S q.val) (p b) := by
  intro P
  let i := ChartIndex.cap b u
  let F := i.atParam q
  have act : i.param q ∈ F.index.active M.atlas.S := mem_univ _
  have eq : M.wedgeDensity (i.param q) = M.wedgeInFrame F := by
    ext j k
    exact (M.frame_sum h _ (M.atlas.frame_active _) j k).trans (M.frame_sum h F act j k).symm
  refine eq.trans ((M.frame_raw h F act).trans ?_)
  change raw (P.relativeDensity (chartParam b u q)) (p b) = _
  rw [P.relativeDensity_cap]

def capRadial (P : BackgroundScale) (o : C2) (r t : ℝ) (x : C2) :=
  capD P.a P.S (zoom o r t x) - 1

theorem cap_seed_affine (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (b : Tip) (u : Bool) [Nonempty (ChartIndex.cap b u).domain]
    (o : C2) (r t : ℝ) (j : Fin 3) :
    ∃ v w : Period, ‖w‖ ≤ 2 ∧ ∀ x ∈ M.zoomDomain (.cap b u) o r t,
      M.zoomSeed (.cap b u) o r t A j x =
        v + capRadial (M.tip b).scale o r t x • w := by
  let i := ChartIndex.cap b u
  let P := (M.tip b).scale
  let n := unitCoord (p b)
  let d : Period := fun k => n ⬝ᵥ A k
  let v : Period := fun k => (1/2:ℝ) * ((1:Mat) j k - A j ⬝ᵥ A k)
  let w : Period := fun k => -(1/2:ℝ) * d j * d k
  have ds (k) : (d k)^2 ≤ 2 := (unit_projection_sq (realizes_pos h b) (A k)).trans
    (M.normalizer_row_sq h hn det k)
  have wn : ‖w‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    rw [Real.norm_eq_abs,abs_le]
    unfold w
    constructor <;> nlinarith only [ds j,ds k,sq_nonneg (d j - d k),sq_nonneg (d j + d k)]
  refine ⟨A⁻¹ *ᵥ v,A⁻¹ *ᵥ w,(inverse_period_norm hn w).trans (by linarith),?_⟩
  intro x hx
  let q : affineDomain := ⟨zoom o r t x,show zoom o r t x ∈ i.domain from i.chart_target ▸ hx.1⟩
  have eq : i.chart.symm (zoom o r t x) = chartParam b u q := i.chart_symm_param q
  change A⁻¹ *ᵥ M.gramForcing A originTriple.val (i.chart.symm (zoom o r t x)) j = _
  rw [eq,gramForcing,M.axis_gram h,M.cap_wedge_formula h b u q,M.origin_quadratic,
    ←Matrix.mulVec_smul,←Matrix.mulVec_add]
  apply congrArg (fun m : Period => A⁻¹ *ᵥ m)
  funext k
  change (1/2:ℝ) * ((1:Mat) j k - (A * raw (capD P.a P.S q.val) (p b) * Aᵀ) j k - 0) =
    v k + (capD P.a P.S q.val - 1) * w k
  simp only [v,w,d,n,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,raw,Fin.sum_univ_three]
  norm_num
  ring

end Ricci5.Kummer.Forms.IndependentMarking
