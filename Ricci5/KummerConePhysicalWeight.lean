import Ricci5.KummerFlatRoughLength

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The physical radius is the fourth root of a⁴+|x|⁴ on the double
cover. In the intermediate regime a/r → 0, the normalised weight
converges at every moving point away from the apex. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatCone
open Hopf LocalMetric LocalMetric.ShiftedSlice
namespace Blowup
variable {a r ν : ℝ}

def weight (a ν : ℝ) (x : Source) := (a^4 + (mass x)^2)^(ν/4)

theorem mass_scale (r : ℝ) (x : Source) : mass (r • x) = r^2 * mass x := by
  simp only [mass,Pi.smul_apply,smul_eq_mul]
  ring

theorem weight_nonneg (a ν : ℝ) (x : Source) : 0 ≤ weight a ν x :=
  Real.rpow_nonneg (by positivity) _

theorem weight_pos {x : Source} (hx : x≠0) (a ν : ℝ) : 0 < weight a ν x :=
  Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos (mass_pos hx))) _

theorem weight_scale (hr : 0<r) (a ν : ℝ) (x : Source) :
    weight a ν (r • x) = r^ν * weight (a/r) ν x := by
  have eq : a^4 + (mass (r • x))^2 = r^4 * ((a/r)^4 + (mass x)^2) := by
    rw [mass_scale]
    field_simp
  have pow : (r^4:ℝ)^(ν/4)=r^ν := by
    rw [← Real.rpow_natCast_mul hr.le]
    congr 1
    push_cast
    ring
  rw [weight,eq,Real.mul_rpow (pow_nonneg hr.le 4) (by positivity),pow,weight]

theorem weight_zero {p : Source} (hp : p≠0) (ν : ℝ) :
    weight 0 ν p = mass p ^ (ν/2) := by
  rw [weight,zero_pow (by decide : 4≠0),zero_add,← Real.rpow_natCast_mul (mass_pos hp).le]
  congr 1
  push_cast
  ring

theorem weight_limit {a : ℕ → ℝ} {x : ℕ → Source} {p : Source}
    (ha : Tendsto a atTop (𝓝 0)) (hp : p≠0) (hx : Tendsto x atTop (𝓝 p)) (ν : ℝ) :
    Tendsto (fun n => weight (a n) ν (x n)) atTop (𝓝 (mass p ^ (ν/2))) := by
  rw [← weight_zero hp]
  have base := (ha.pow 4).add (((mass_smooth.continuous.tendsto p).comp hx).pow 2)
  exact base.rpow_const (Or.inl (add_pos_of_nonneg_of_pos (by positivity)
    (sq_pos_of_pos (mass_pos hp))).ne')

theorem length_scale (hr : 0<r) (a ν : ℝ) (m : Source → CoordinateMatrix 4)
    (b : Source → Source) (x : Source) :
    weight (a/r) ν x * Dilation.dualLength (Dilation.metric 0 r m x)
      (Dilation.form 0 r b (r^ν) x) =
    weight a ν (r • x) * Dilation.dualLength (m (r • x)) (b (r • x)) := by
  change weight (a/r) ν x * Dilation.dualLength (m (Dilation.coord 0 r x))
    (fun j => r^ν * b (Dilation.coord 0 r x) j) = _
  rw [Dilation.coord,zero_add,weight_scale hr,
    Dilation.dualLength_mul _ _ (Real.rpow_pos_of_pos hr ν).le]
  ring

theorem forcing_scale (hr : 0<r) (a ν : ℝ) (m : Source → CoordinateMatrix 4)
    (b : Source → Source) (x : Source) :
    weight (a/r) (ν+2) x * Dilation.dualLength (Dilation.metric 0 r m x)
      (roughOne (Dilation.metric 0 r m) (Dilation.form 0 r b (r^ν)) x) =
    weight a (ν+2) (r • x) * Dilation.dualLength (m (r • x)) (roughOne m b (r • x)) := by
  have eq : roughOne (Dilation.metric 0 r m) (Dilation.form 0 r b (r^ν)) x =
      Dilation.form 0 r (roughOne m b) (r^(ν+2)) x :=
    funext fun j => (Dilation.normalized 0 m b hr ν x j).2
  rw [eq,length_scale hr]

end Blowup

end Ricci5.Kummer.FlatCone
