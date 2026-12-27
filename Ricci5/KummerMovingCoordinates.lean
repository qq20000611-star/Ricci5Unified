import Ricci5.KummerMovingDisk
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Material derivatives for straightening the actual tube on its flat
double cover. The target is any real normed space, including an entire
array of tensor coefficients in the fixed material frame. -/
noncomputable section
open Function
namespace Ricci5.Kummer.MovingDisk

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def sectionPath (r : ℝ → ℝ) (x : E) (z : ℝ) : ℝ × E := (z,(r z)⁻¹ • x)
def sectionSpeed (r : ℝ → ℝ) (x : E) (z : ℝ) : ℝ × E := (1,(-deriv r z/(r z)^2) • x)
def sectionAcceleration (r : ℝ → ℝ) (x : E) (z : ℝ) : ℝ × E :=
  (0,(2*(deriv r z)^2/(r z)^3-deriv (deriv r) z/(r z)^2) • x)

theorem sectionPath_hasDerivAt {r : ℝ → ℝ} {z : ℝ} (h : DifferentiableAt ℝ r z)
    (hn : r z ≠ 0) (x : E) : HasDerivAt (sectionPath r x) (sectionSpeed r x z) z :=
  (hasDerivAt_id z).prodMk ((h.hasDerivAt.fun_inv hn).smul_const x)

theorem sectionSpeed_hasDerivAt {r : ℝ → ℝ} {z : ℝ} (h : DifferentiableAt ℝ r z)
    (h' : DifferentiableAt ℝ (deriv r) z) (hn : r z ≠ 0) (x : E) :
    HasDerivAt (sectionSpeed r x) (sectionAcceleration r x z) z := by
  have e := h'.hasDerivAt.neg.div (h.hasDerivAt.pow 2) (pow_ne_zero 2 hn)
  simp only [Pi.pow_apply,Pi.neg_apply] at e
  have coef : HasDerivAt (fun t => -deriv r t/(r t)^2)
      (2*(deriv r z)^2/(r z)^3-deriv (deriv r) z/(r z)^2) z := by
    convert e using 1; field_simp [hn]; ring
  exact (hasDerivAt_const z (1:ℝ)).prodMk (coef.smul_const x)

/-- The true first derivative at fixed physical position. -/
theorem material_first (U : ℝ × E → V) {r : ℝ → ℝ} {z : ℝ} (x : E)
    (hr : DifferentiableAt ℝ r z) (hn : r z ≠ 0) (hU : DifferentiableAt ℝ U (sectionPath r x z)) :
    deriv (fun t => U (sectionPath r x t)) z =
      fderiv ℝ U (sectionPath r x z) (sectionSpeed r x z) :=
  (hU.hasFDerivAt.comp_hasDerivAt z (sectionPath_hasDerivAt hr hn x)).deriv

/-- The full second derivative retains both axial--transverse mixed
directions and the acceleration multiplying a first derivative. -/
theorem material_second (U : ℝ × E → V) {r : ℝ → ℝ} {z : ℝ} (x : E)
    (hr : ContDiff ℝ 2 r) (hn : ∀ t,r t ≠ 0) (hU : ContDiff ℝ 2 U) :
    let p := sectionPath r x z
    let v := sectionSpeed r x z
    deriv (deriv (fun t => U (sectionPath r x t))) z =
      (fderiv ℝ (fderiv ℝ U) p v) v+fderiv ℝ U p (sectionAcceleration r x z) := by
  have rr := hr.differentiable (by decide)
  have dr : ContDiff ℝ 1 (deriv r) := hr.deriv'
  have du : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by decide)
  have first : deriv (fun t => U (sectionPath r x t)) =
      fun t => fderiv ℝ U (sectionPath r x t) (sectionSpeed r x t) :=
    funext fun t => material_first U x (rr t) (hn t) (hU.differentiable (by decide) _)
  rw [first]
  have hp := sectionPath_hasDerivAt (rr z) (hn z) x
  have hv := sectionSpeed_hasDerivAt (rr z) (dr.differentiable (by decide) z) (hn z) x
  exact (((du.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt z hp).clm_apply hv).deriv

theorem sectionSpeed_scaled {r : ℝ → ℝ} {z : ℝ} (hn : r z ≠ 0) (y : E) :
    sectionSpeed r (r z • y) z=(1,(-deriv r z/r z) • y) := by
  refine Prod.ext (by rfl) ?_
  change _ • (r z • y)=_
  rw [smul_smul]; congr 1; field_simp

theorem sectionAcceleration_scaled {r : ℝ → ℝ} {z : ℝ} (hn : r z ≠ 0) (y : E) :
    sectionAcceleration r (r z • y) z=(0,(2*(deriv r z/r z)^2-deriv (deriv r) z/r z) • y) := by
  refine Prod.ext (by rfl) ?_
  change _ • (r z • y)=_
  rw [smul_smul]; congr 1; field_simp

/-- Principal symbol: the square of the axial derivative after its
transverse shear, plus the pulled-back transverse principal symbol. -/
def symbol (b ξ : ℝ) (y : E) (η : E →L[ℝ] ℝ) (q : ℝ) := (ξ-b*η y)^2+q

theorem scalar_symbol_close {δ ξ q N d : ℝ} (hd : 0≤δ) (hd' : δ≤1) (hN : 0≤N)
    (hz : |d|≤δ*N) (hq : |q-N^2|≤δ*N^2) :
    |((ξ-d)^2+q)-(ξ^2+N^2)|≤3*δ*(ξ^2+N^2) := by
  have hs : d^2 ≤ δ*N^2 := by
    have s := sq_le_sq₀ (abs_nonneg d) (mul_nonneg hd (hN)) |>.mpr hz
    rw [sq_abs,mul_pow δ N] at s
    exact s.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd')] : δ^2≤δ) (sq_nonneg _))
  have cross : 2*|ξ| * |d|≤δ*(ξ^2+N^2) := by
    calc
      _ ≤ 2*|ξ| * (δ*N) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hd (sq_nonneg (|ξ|-N)),sq_abs ξ]
  have hx : |2*ξ*d|≤δ*(ξ^2+N^2) := by simpa [abs_mul] using cross
  have e : ((ξ-d)^2+q)-(ξ^2+N^2)=d^2-2*ξ*d+(q-N^2) := by ring
  rw [e]
  have a : |d^2-2*ξ*d|≤d^2+|2*ξ*d| := by
    calc
      _ ≤ |d^2|+|2*ξ*d| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (sq_nonneg d)]
  have c := abs_add_le (d^2-2*ξ*d) (q-N^2)
  linarith [mul_nonneg hd (sq_nonneg ξ)]

theorem symbol_close {δ b ξ q : ℝ} (hd : 0≤δ) (hd' : δ≤1) (y : E) (η : E →L[ℝ] ℝ)
    (hb : |b| * ‖y‖≤δ) (hq : |q-‖η‖^2|≤δ*‖η‖^2) :
    |symbol b ξ y η q-(ξ^2+‖η‖^2)| ≤ 3*δ*(ξ^2+‖η‖^2) := by
  have hz : |b*η y|≤δ*‖η‖ := by
    rw [abs_mul]
    calc
      _ ≤ |b| * (‖η‖*‖y‖) := mul_le_mul_of_nonneg_left (η.le_opNorm y) (abs_nonneg _)
      _ = (|b| * ‖y‖)*‖η‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  exact scalar_symbol_close hd hd' (norm_nonneg η) hz hq

theorem symbol_elliptic {δ b ξ q : ℝ} (hd : 0≤δ) (small : δ≤1/6) (y : E) (η : E →L[ℝ] ℝ)
    (hb : |b| * ‖y‖≤δ) (hq : |q-‖η‖^2|≤δ*‖η‖^2) :
    (ξ^2+‖η‖^2)/2 ≤ symbol b ξ y η q ∧ symbol b ξ y η q ≤ 3/2*(ξ^2+‖η‖^2) := by
  obtain ⟨lo,hi⟩ := abs_le.mp (symbol_close (ξ:=ξ) hd (by linarith) y η hb hq)
  have h := mul_nonneg (by linarith : 0≤1/6-δ) (add_nonneg (sq_nonneg ξ) (sq_nonneg ‖η‖))
  constructor <;> linarith

end Ricci5.Kummer.MovingDisk
