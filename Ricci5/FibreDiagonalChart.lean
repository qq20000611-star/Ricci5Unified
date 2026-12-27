import Ricci5.FibreRoughWeight

/-! B2 in a resolution chart. Unlike a uniform coordinate dilation,
a cap chart fixes the base and multiplies the fibre coordinate by a². -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice.DiagonalChart
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ} {w : CoordinateSpace d} {a : ℝ}

def point (w x : CoordinateSpace d) : CoordinateSpace d := fun j => w j * x j

def changeOfBasis (hw : ∀ i, w i ≠ 0) : CoordinateSpace d ≃L[ℝ] CoordinateSpace d where
  toFun := point w
  invFun := point (fun i => (w i)⁻¹)
  map_add' := by intro x y; funext j; simp [point,mul_add]
  map_smul' := by intro c x; funext j; simp [point]; ring
  left_inv := by intro x; funext j; simp [point,hw]
  right_inv := by intro x; funext j; simp [point,hw]
  continuous_toFun := by unfold point; fun_prop
  continuous_invFun := by unfold point; fun_prop

theorem directional (hw : ∀ i, w i ≠ 0) (f : CoordinateSpace d → ℝ) (i : Fin d)
    (x : CoordinateSpace d) :
    D (fun y => f (point w y)) i x = w i * D f i (point w x) := by
  let T := changeOfBasis hw
  have he : T (Pi.single i 1) = w i • (Pi.single i 1 : CoordinateSpace d) := by
    funext j
    change w j * (Pi.single i (1:ℝ) : CoordinateSpace d) j = _
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  change fderiv ℝ (f ∘ T) x _ = w i * fderiv ℝ f (T x) _
  rw [T.comp_right_fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (T x) (T (Pi.single i 1)) = _
  rw [he,map_smul,smul_eq_mul]

def congruence (v : CoordinateSpace d) (m : CoordinateMatrix d) : CoordinateMatrix d :=
  Matrix.of fun i j => (v i * v j) * m i j

theorem congruence_eq (v : CoordinateSpace d) (m : CoordinateMatrix d) :
    congruence v m = diagonal v * m * diagonal v := by
  ext i j
  simp [congruence,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

theorem inverse (hw : ∀ i, w i ≠ 0) (m : CoordinateMatrix d) (i j : Fin d) :
    (congruence w m)⁻¹ i j = ((w i)⁻¹ * (w j)⁻¹) * m⁻¹ i j := by
  have inv : (diagonal w)⁻¹ = diagonal (fun i => (w i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    ext k l
    by_cases h : k=l <;> simp [Matrix.one_apply,h,hw]
  rw [congruence_eq,Matrix.mul_inv_rev,Matrix.mul_inv_rev,inv]
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

def metric (w : CoordinateSpace d) (a : ℝ) (m : CoordinateSpace d → CoordinateMatrix d)
    (x : CoordinateSpace d) := congruence (fun j => w j / a) (m (point w x))

def form (w : CoordinateSpace d) (c : ℝ) (b : CoordinateSpace d → CoordinateSpace d)
    (x : CoordinateSpace d) : CoordinateSpace d := fun i => (c * w i) * b (point w x) i

theorem inv_metric (hw : ∀ i, w i ≠ 0) (ha : 0<a)
    (m : CoordinateSpace d → CoordinateMatrix d) (x : CoordinateSpace d) (i j : Fin d) :
    (metric w a m x)⁻¹ i j = (a^2 / (w i*w j)) * (m (point w x))⁻¹ i j := by
  rw [metric,inverse (fun k => div_ne_zero (hw k) ha.ne')]
  rw [inv_div,inv_div,div_mul_div_comm,pow_two]

end Ricci5.LocalMetric.ShiftedSlice.DiagonalChart
