import Ricci5.KummerShellWeight
import Ricci5.KummerMovingCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The transverse quadratic form at the moving boundary comes from the
true covector norm of the cut-off Kummer metric. The material axial
direction is a shear of its flat-cover direction. -/
noncomputable section
namespace Ricci5.Kummer.MovingDisk
open CanonicalForm CapMetric HodgeAffine Annular FibreWeight Radial

private theorem sqrt_ratio {b : ℝ} (hb : 0<b) (a : ℝ) :
    let U := Real.sqrt (b^2+a^4)/b
    let e := a^4/b^2
    1≤U ∧ U≤1+e ∧ 1-e≤U⁻¹ ∧ U⁻¹≤1 := by
  let U := Real.sqrt (b^2+a^4)/b
  let e := a^4/b^2
  have hu : 1≤U := (one_le_div hb).mpr <| Real.le_sqrt_of_sq_le (by linarith [show 0≤a^4 by positivity])
  have H : U^2=1+e := by
    dsimp [U,e]
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp [hb.ne']
  have epos : 0≤e := div_nonneg (by positivity) (sq_nonneg _)
  have hup : U≤1+e := by nlinarith only [H,mul_nonneg (sub_nonneg.mpr hu) (zero_le_one.trans hu)]
  have eu := mul_le_mul_of_nonneg_left hu epos
  have u0 := zero_lt_one.trans_le hu
  refine ⟨hu,hup,?_,inv_le_one_of_one_le₀ hu⟩
  rw [←one_div]
  apply (le_div_iff₀ u0).mpr
  nlinarith only [eu,hup]

/-- At any positive flat squared radius b below the gluing annulus, the
relative deviation of the entire dual quadratic form is at most a⁴/b². -/
theorem inner_dual_close (P : BackgroundScale) {z : C2} (hb : 0<flatNorm z)
    (hS : flatNorm z<P.S) (w : C2) :
    |coneDual (momentum P.a P.S (flatNorm z)) (density P.a P.S (flatNorm z)) z w-flatNorm w| ≤
      P.a^4/(flatNorm z)^2*flatNorm w := by
  let b := flatNorm z
  let Q := Real.sqrt (b^2+P.a^4)
  let U := Q/b
  let e := P.a^4/b^2
  let A := Complex.normSq (covPair w (transverse z))/b
  let B := Complex.normSq (covPair w z)/b
  have hA : 0≤A := div_nonneg (Complex.normSq_nonneg _) hb.le
  have hB : 0≤B := div_nonneg (Complex.normSq_nonneg _) hb.le
  have he : 0≤e := div_nonneg (by positivity) (sq_nonneg _)
  have hQ : 0<Q := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (by positivity))
  have W : A+B=flatNorm w := by
    dsimp [A,B,b]
    rw [←add_div,dual_lagrange,mul_div_cancel_left₀ _ hb.ne']
  obtain ⟨lo,hi,il,ih⟩ := sqrt_ratio hb P.a
  change 1≤U at lo
  change U≤1+e at hi
  change 1-e≤U⁻¹ at il
  change U⁻¹≤1 at ih
  obtain ⟨m,d⟩ := inner_model P.a P.hS hS
  rw [m,d]
  have q : coneDual Q 1 z w=U⁻¹*A+U*B := by
    change Q⁻¹*Complex.normSq _+(1/Q*b^2)⁻¹*Complex.normSq _=_
    dsimp [U,A,B]
    have b0 : b≠0 := hb.ne'
    field_simp [b0,hQ.ne']
  change |coneDual Q 1 z w-flatNorm w|≤e*flatNorm w
  rw [q,←W,abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right il hA,mul_le_mul_of_nonneg_right lo hB,mul_nonneg he hB]
  · nlinarith only [mul_le_mul_of_nonneg_right ih hA,mul_le_mul_of_nonneg_right hi hB,mul_nonneg he hA]

def principal (P : BackgroundScale) (z y w : C2) (ξ v : ℝ) :=
  (ξ-v*(covPair w y).re)^2+
    coneDual (momentum P.a P.S (flatNorm z)) (density P.a P.S (flatNorm z)) z w

/-- The actual inverse metric and the boundary motion enter one scalar
principal symbol for every tensor component in the material frame. -/
theorem inner_principal_close (P : BackgroundScale) {z y : C2} (hb : 0<flatNorm z)
    (hS : flatNorm z<P.S) (hy : flatNorm y≤1) (w : C2) (ξ : ℝ)
    {v δ : ℝ} (hd : 0≤δ) (hd' : δ≤1) (hv : |v|≤δ) (hg : P.a^4/(flatNorm z)^2≤δ) :
    |principal P z y w ξ v-(ξ^2+flatNorm w)|≤3*δ*(ξ^2+flatNorm w) := by
  have W : 0≤flatNorm w := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have sq : (covPair w y).re^2≤flatNorm w := by
    have e := dual_lagrange y w
    have b := mul_le_mul_of_nonneg_right hy W
    have im := sq_nonneg (covPair w y).im
    have sp := Complex.normSq_nonneg (covPair w (transverse y))
    have rr : (covPair w y).re^2≤Complex.normSq (covPair w y) := by
      rw [Complex.normSq_apply]; nlinarith only [im]
    nlinarith only [e,b,rr,sp]
  have dy : |v*(covPair w y).re|≤δ*Real.sqrt (flatNorm w) := by
    rw [abs_mul]
    exact mul_le_mul hv (Real.le_sqrt_of_sq_le (by rwa [sq_abs])) (abs_nonneg _) hd
  have g := (inner_dual_close P hb hS w).trans (mul_le_mul_of_nonneg_right hg W)
  simpa only [principal,Real.sq_sqrt W] using
    (scalar_symbol_close (ξ:=ξ) hd hd' (Real.sqrt_nonneg (flatNorm w)) dy
      (by simpa only [Real.sq_sqrt W] using g))

end Ricci5.Kummer.MovingDisk
