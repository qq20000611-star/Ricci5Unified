import Ricci5.KummerCoreArithmetic
import Ricci5.KummerBackgroundEstimate
import Ricci5.KummerShellWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The shell tests stay in a fixed annulus. The density error at the
physical scale controls the radial eigenvalue even when the shell radius
is as small as the background scale. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder
open Concentration Concentration.Physical Concentration.Physical.CutMetric

private theorem shell_density_bounds (P : BackgroundScale) {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    0 < densityN ((P.a/r)^4) (r^2/P.S) b ∧ densityN ((P.a/r)^4) (r^2/P.S) b ≤ 2 := by
  rw [← (Annular.rescale hr P.hS P.a b).2]
  have h := Radial.density_error P.a cutoffDerivativeBound P.hS (mul_pos (sq_pos_of_pos hr) hb)
    cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2
  have small : P.a^4*cutoffDerivativeBound/(2*P.S^2) < 1 :=
    (div_lt_one (mul_pos (by norm_num) (sq_pos_of_pos P.hS))).mpr P.small
  obtain ⟨lo,hi⟩ := abs_lt.mp (h.trans_lt small)
  constructor <;> linarith

private theorem shell_dual_bound (P : BackgroundScale) {r : ℝ} (hr : P.a ≤ r)
    {z : C2} (lo : 1/2 ≤ flatNorm z) (hi : flatNorm z ≤ 2) (w : C2) :
    flatNorm w ≤ 8 * normalizedConeDual ((P.a/r)^4) (r^2/P.S) z w := by
  let b := flatNorm z
  let t := (P.a/r)^4
  let s := r^2/P.S
  let Q := momentumN t s b
  let D := densityN t s b
  have bp : 0 < b := lt_of_lt_of_le (by norm_num) lo
  have rp := P.ha.trans_le hr
  have tp : 0 ≤ t := by unfold t; positivity
  have t1 : t ≤ 1 := pow_le_one₀ (div_nonneg P.ha.le rp.le) ((div_le_one rp).mpr hr)
  have qlo : b ≤ Q := momentum_lower tp bp s
  have qp : 0 < Q := bp.trans_le qlo
  have qsq : Q^2 = b^2 + t * Radial.cutoff (s*b) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg tp (Radial.cutoff_nonneg _)))
  have bhi : b ≤ 2 := hi
  have qhi : Q ≤ 4 := by
    nlinarith only [qsq,mul_self_le_mul_self bp.le bhi,t1,
      mul_le_of_le_one_right tp (Radial.cutoff_le_one (s*b))]
  have d : 0 < D ∧ D ≤ 2 := shell_density_bounds P rp bp
  have radial : D/Q*b^2 ≤ 4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ qp]
    nlinarith only [mul_le_mul_of_nonneg_right d.2 (sq_nonneg b),
      mul_le_mul_of_nonneg_right bhi bp.le,qlo]
  have a : 1/4 ≤ Q⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le qp qhi
  have c : 1/4 ≤ (D/Q*b^2)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (mul_pos (div_pos d.1 qp) (sq_pos_of_pos bp)) radial
  let A := Complex.normSq (covPair w (transverse z))
  let B := Complex.normSq (covPair w z)
  have ab : A+B = b*flatNorm w := dual_lagrange z w
  have wa : 0 ≤ flatNorm w := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have An : 0 ≤ A := Complex.normSq_nonneg _
  have Bn : 0 ≤ B := Complex.normSq_nonneg _
  change flatNorm w ≤ 8 * (Q⁻¹*A + (D/Q*b^2)⁻¹*B)
  have blo : 1/2 ≤ b := lo
  linarith only [ab,mul_le_mul_of_nonneg_right blo wa,
    mul_le_mul_of_nonneg_right a An,mul_le_mul_of_nonneg_right c Bn]

theorem uniform_shell_components {ν : ℝ} (lo : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : BackgroundScale} {u : OneForm} {B h r : ℝ}
      {b : Tip} {i : Bool} {z : C2}, 0 ≤ B → atWeight (geometry P) (ν+2) u B →
      0 < h → h ≤ 1 → Admissible P h (.shell b i r z) →
      ∀ (j : I) (x : E), x ∈ closedBall (0:E) h → |shellReal r (-(ν+2)) b i z u j x| ≤ C*B := by
  let δ := -(ν+2)
  let K := (1/4:ℝ)^(δ/2)
  have kp : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨Real.sqrt (8*K),by positivity,?_⟩
  intro P u B h r b i z hB hu _ _ ad j x hx
  have hr := P.ha.trans_le ad.1
  let q := location z x
  obtain ⟨leadB,rad,low,high⟩ := ad.2.2.2 x hx
  have nz : lead i q ≠ 0 := norm_pos_iff.mp (P.ha.trans_le leadB)
  have far : r^2*flatNorm q < coreRadius^2 := rad.trans_lt (by core_bound)
  obtain ⟨f,hf,_⟩ := kummer_energy P b i hr nz far
  have nz' : lead i (r • q) ≠ 0 := by
    rw [show lead i (r • q) = r • lead i q by cases i <;> rfl]
    exact smul_ne_zero hr.ne' nz
  have qp : 0 < flatNorm q := lt_of_lt_of_le (by norm_num) low
  have bound := (weight_iff P (ν+2) u hB).mp hu (chartParam b i f)
  rw [← shell_mass P δ u b i hr q f hf.symm nz' qp] at bound
  have minr : 1/4 ≤ (P.a/r)^4 + flatNorm q^2 := by
    have sq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) low
    unfold q
    nlinarith only [sq,show 0 ≤ (P.a/r)^4 by positivity]
  have den : ((P.a/r)^4 + flatNorm q^2)^(δ/2) ≤ K :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) minr (by unfold δ; linarith)
  have massB := (div_le_iff₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) minr) _)).mp bound
  have total : sumSquares (shellReal r δ b i z u) x ≤ (8*K)*B^2 := by
    rw [shellReal_square]
    apply (shell_dual_bound P ad.1 low high _).trans
    rw [mul_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_left (massB.trans (mul_le_mul_of_nonneg_left den (sq_nonneg _)))
      (by norm_num)
  have rep := coordinate_bound total j
  rw [Real.sqrt_mul (by positivity : 0 ≤ 8*K),Real.sqrt_sq hB] at rep
  exact rep

end Ricci5.Kummer.RealGeometry

