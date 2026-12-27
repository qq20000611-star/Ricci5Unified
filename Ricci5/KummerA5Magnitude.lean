import Ricci5.KummerA5Exhaust

/-! # The Euclidean size of the phase pair and its scaling law -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

abbrev Phase := Vector (Fin 2)
def mag (W : Phase) (u : Point) := Real.sqrt ((W 0 .v u)^2 + (W 1 .v u)^2)
def halfScale (W : Phase) (u : Point) := Real.sqrt (mag W u)

variable {U V : Phase} {u v : Point} {p : Params} {b : Pattern} {A a B : ℝ}

theorem mag_nn (W : Phase) (u : Point) : 0 ≤ mag W u := Real.sqrt_nonneg _
theorem mag_sq (W : Phase) (u : Point) :
    mag W u ^ 2 = (W 0 .v u)^2 + (W 1 .v u)^2 := Real.sq_sqrt (by positivity)

theorem mag_le (W : Phase) (u : Point) :
    mag W u ≤ |W 0 .v u| + |W 1 .v u| := by
  rw [←sq_le_sq₀ (mag_nn _ _) (by positivity),mag_sq]
  nlinarith [sq_abs (W 0 .v u),sq_abs (W 1 .v u),
    mul_nonneg (abs_nonneg (W 0 .v u)) (abs_nonneg (W 1 .v u))]

theorem le_mag (W : Phase) (u : Point) (i : Fin 2) : |W i .v u| ≤ mag W u := by
  rw [←sq_le_sq₀ (abs_nonneg _) (mag_nn _ _),mag_sq,sq_abs]
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;> nlinarith [sq_nonneg (W 0 .v u),
    sq_nonneg (W 1 .v u)]

theorem mag_zero (W : Phase) (u : Point) : mag W u = 0 ↔ ∀ i, W i .v u = 0 := by
  constructor
  · intro h i; exact abs_nonpos_iff.mp ((le_mag W u i).trans_eq h)
  intro h; simp [mag,h]

theorem mag_smul (A : ℝ) (W : Phase) (u : Point) : mag (A • W) u = |A| * mag W u := by
  rw [←sq_eq_sq₀ (mag_nn _ _) (mul_nonneg (abs_nonneg _) (mag_nn _ _)),mag_sq,
    mul_pow,sq_abs,mag_sq]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,mul_add]

theorem mag_correct (a : 0 < A) (e : Errors p b) (u : Point) :
    mag (corrected A e) u = A * mag (corePair (relative A e)) u := by
  rw [correct_scale a,mag_smul,abs_of_pos a]

theorem mag_upper (W : Phase) (u : Point) (a : ∀ i, |W i .v u| ≤ B) : mag W u ≤ 2*B := by
  rw [two_mul]; exact (mag_le _ _).trans (add_le_add (a _) (a _))

theorem mag_cont (W : Phase) (h : ∀ i, ContinuousOn (W i .v) p.strip) :
    ContinuousOn (mag W) p.strip :=
  ((ContinuousOn.pow (h 0) 2).add (ContinuousOn.pow (h 1) 2)).sqrt

theorem core_regular (e : Errors p b) (i : Fin 2) : Regular p b (corePair e i) p.n :=
  seed_plus 1 i (e i)

theorem corrected_regular (A : ℝ) (e : Errors p b) (i : Fin 2) :
    Regular p b (corrected A e i) p.n := seed_plus A i (e i)

theorem mag_correct_cont (A : ℝ) (e : Errors p b) :
    ContinuousOn (mag (corrected A e)) p.strip :=
  mag_cont _ fun i => (corrected_regular A e i).forward.cont

theorem mag_correct_circ (A : ℝ) (e : Errors p b) : periodic p (mag (corrected A e)) := by
  intro t m x
  simp only [mag,(corrected_regular A e _).forward.circ t m x]

end Ricci5.Kummer.Terminal
