import Ricci5.KummerPotentialHermitian
import Ricci5.KummerMongeTrace
import Ricci5.KummerScalarMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A pointwise determinant test for positivity of the compact corrected
Kähler form along the actual line segment of potentials. -/
noncomputable section
open Set Function
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RealGeometry RadialHodge Wirtinger

theorem baseForm_first_pos (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) :
    0<upperEntry (baseForm P F) 0 1 := by
  have pos := chart_positive P.ha P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small
    F.index F.parameter (v:=((1,0):C2)) (by simp)
  rw [←metric_diagonal] at pos
  rw [upperEntry,baseForm_matrix]
  simpa [matrixPair,oriented] using pos

theorem positive_of_density_path (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f)
    (pos : ∀ y t, t∈Icc (0:ℝ) 1 → 0<mongeDensity P (fun z => t*f z) 1 y) :
    PositivePotential P f := by
  intro y
  let F := P.frame y
  let B := baseForm P F
  let H := exactKahlerChart F f
  let A := fun t : ℝ => hermitianCoefficients (B+t • H)
  have hp : 0<formPf B := by rw [show B=baseForm P F from rfl,baseForm_pf]; exact chart_hessian_det_pos P _ _
  have allDet (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<(A t).determinant := by
    have htf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (fun z => t*f z) :=
      (show ContDiff ℝ (⊤:ℕ∞) (fun u : ℝ => t*u) from contDiff_const.mul contDiff_id).contMDiff.comp hf
    have e := corrected_determinant P htf y
    unfold potentialForm at e
    rw [exactKahler_scale hf] at e
    exact e.symm ▸ mul_pos (pos y t ht) hp
  have first (t : ℝ) : (A t).a=upperEntry B 0 1+t*upperEntry H 0 1 := by
    simp [A,hermitianCoefficients,upperEntry]
  have hbase : 0<upperEntry B 0 1 := baseForm_first_pos P F
  have firstPos : 0<(A 1).a := by
    by_contra! bad
    have slope : upperEntry H 0 1<0 := by rw [first,one_mul] at bad; linarith
    let t := upperEntry B 0 1 / (-upperEntry H 0 1)
    have reach : t∈Icc (0:ℝ) 1 := by
      refine ⟨(div_pos hbase (neg_pos.mpr slope)).le,(div_le_one (neg_pos.mpr slope)).mpr ?_⟩
      rw [first,one_mul] at bad; linarith
    have zero : (A t).a=0 := by
      rw [first]; dsimp only [t]; field_simp [slope.ne]
      ring
    have impossible := allDet t reach
    rw [Form.determinant,zero,zero_mul,zero_sub] at impossible
    linarith only [impossible,Complex.normSq_nonneg (A t).off]
  have final : (A 1).positive := ⟨firstPos,allDet 1 ⟨zero_le_one,le_rfl⟩⟩
  simpa only [A,F,B,H,one_smul,potentialForm] using final

/-- Uniform control of the linear and quadratic terms keeps the corrected
form in the positive cone on the whole line segment. -/
theorem positive_of_small_coefficients (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f)
    (small : ∀ y, |mongeLinear P f y|+|mongeDensity P f 0 y|<1) : PositivePotential P f := by
  apply positive_of_density_path P hf
  intro y t ht
  rw [mongeDensity_polynomial P hf]
  simp only [one_pow,one_mul]
  have t2 := pow_le_one₀ ht.1 ht.2 (n:=2)
  have low {a u : ℝ} (ua : 0≤u) (ub : u≤1) : -|a|≤u*a := by
    calc
      -|a| ≤ -(u*|a|) := neg_le_neg (mul_le_of_le_one_left (abs_nonneg a) ub)
      _ = u*(-|a|) := (mul_neg ..).symm
      _ ≤ u*a := mul_le_mul_of_nonneg_left (neg_abs_le a) ua
  linarith only [low (a:=mongeLinear P f y) ht.1 ht.2,low (a:=mongeDensity P f 0 y) (sq_nonneg t) t2,small y]

end Ricci5.Kummer.Forms
