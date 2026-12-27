import Ricci5.KummerMicroscopeLocal

/-! # General shifted parabolic observations on an axial phase path -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Microscope

open Kummer Kummer.AxisHeat Kummer.Main Kummer.Terminal Terminal.Mirror
open Panel
open AxialFamily (stamp at_angle stamp_on)
open Outside (duration duration_pos)
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
open AtlasHeat
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c h : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

open Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T : ℝ}
  {A : I → Stage L} {a : ∀ n, Focus (A n)} {σ δ : I → ℝ} {o : Spin}

def atTime (s r : ℝ) (z : Y) := s+r^2*z.1
def angle (u r : ℝ) (z : Y) := u+r*z.2 0
def atPin (L : Setup) (s r u : ℝ) (z : Y) : Point := (L.b+atTime s r z,angle u r z)

def sample (a : Focus i) (s r : ℝ) (z : Y) (e : atTime s r z ∈ Icc 0 i.T) :
    Focus i := ⟨_,angle a.u r z,e⟩

def phase (a : Focus i) (s r : ℝ) (z : Y) :=
  (a.mass^2)⁻¹ • i.path (atTime s r z) (Circle.exp (angle a.u r z))

structure Grid (l : Filter I) (a : ∀ n, Focus (A n)) (σ δ : I → ℝ) (T : ℝ) (z : Y) : Prop where
  pos : ∀ᶠ n in l, 0 < δ n
  slow : Tendsto (fun n => δ n/(a n).extent) l (𝓝 0)
  delay : ∃ C : ℝ, ∀ᶠ n in l, |σ n - (a n).t| ≤ C * δ n^2
  lands : ∀ᶠ v in joint l T z, atTime (σ v.1) (δ v.1) v.2 ∈ Icc 0 (A v.1).T

theorem pair (a : Focus i) (s : ℝ) (k : 0 < r) (m : Near z y h) :
    distP (atPin L s r a.u z) (atPin L s r a.u y) ≤ 2*r*h := by
  have e : |y.2 0-z.2 0| ≤ h := by
    have b := PiLp.norm_apply_le (y.2-z.2) 0
    rw [Real.norm_eq_abs] at b
    exact b.trans m.space
  suffices Close (atPin L s r a.u z) (atPin L s r a.u y) (r*h) by
    linarith [this.dist]
  constructor
  · simp only [atPin,angle,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos k]
    exact mul_le_mul_of_nonneg_left e k.le
  simp only [atPin,atTime,add_sub_add_left_eq_sub,←mul_sub,abs_mul,
    abs_of_nonneg (sq_nonneg r),mul_pow]
  exact mul_le_mul_of_nonneg_left m.time (sq_nonneg _)

end Ricci5.Microscope
