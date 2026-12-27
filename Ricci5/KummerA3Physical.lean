import Ricci5.KummerA3Boxes

/-! # Unscaled material shells and the reference amplitude -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory Ricci5.PeriodMoments
open scoped RealInnerProductSpace
variable {U E : Type*} [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α σ K F W : ℝ} {b : Box} {S : Set AxialPoint} {f : AxialPoint → ℝ}

theorem scaled_box {T : Type*} [PseudoMetricSpace T] {S : Set T}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : T → V} {Q Q' r : ℝ} (h : BoxBound S α u Q)
    (hr : 0 ≤ r) (hp : r*Q ≤ Q') : BoxBound S α (fun y => r • u y) Q' where
  size x hx := by
    rw [norm_smul,Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (h.size _ hx) hr).trans hp
  diff x hx y hy := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (h.diff x hx y hy) hr).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hp (by positivity))

/-- Q and W are the pointwise unscaled shell amplitudes for the
    density and section. Both include the axial Hölder seminorm at
    scale a, with the same reference measure for the whole box. -/
structure Pair (U E : Type*) [MeasurableSpace U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Box) (α K r Q W : ℝ) (f : AxialPoint → ℝ) where
  μ : Measure U
  R : Set U
  q : AxialPoint → U → E
  u : AxialPoint → U → E
  finite : μ R ≠ ⊤
  volume : μ.real R ≤ K*r^4
  dual : ∀ x ∈ b.domain, AEStronglyMeasurable (q x) (μ.restrict R)
  field : ∀ x ∈ b.domain, AEStronglyMeasurable (u x) (μ.restrict R)
  test : ∀ᵐ y ∂μ.restrict R, BoxBound b.domain α (fun x => q x y) (K*Q)
  section_bound : ∀ᵐ y ∂μ.restrict R, BoxBound b.domain α (fun x => u x y) (K*W)
  integral : ∀ x ∈ b.domain, f x = ∫ y in R, ⟪q x y,u x y⟫ ∂μ

def Box.rescale (b : Box) (f : AxialPoint → ℝ) (x : AxialPoint) := b.a^2/b.A * f x

theorem Pair.normalized {r Q W Q' W' : ℝ}
    (p : Pair U E b α K r Q W f) (hk : 0 ≤ K) (hr : 0 < r)
    {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : m*n = b.a^2/b.A)
    (ht : m*Q ≤ Q'/r^4) (hw : n*W ≤ W') :
    Piece (U:=U) (E:=E) b.domain α K Q' W' (b.rescale f) := by
  refine ⟨r,p.R,p.μ,fun x y => m • p.q x y,fun x y => n • p.u x y,
    ⟨hr,p.finite,p.volume,?_,?_,?_,?_⟩,?_⟩
  · filter_upwards [p.test] with y hy
    exact scaled_box hy hm (by rw [mul_left_comm, mul_div_assoc]
                               exact mul_le_mul_of_nonneg_left ht hk)
  · filter_upwards [p.section_bound] with y hy
    exact scaled_box hy hn (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hw hk)
  · exact fun x hx => (p.dual x hx).const_smul m
  · exact fun x hx => (p.field x hx).const_smul n
  intro x hx
  simp only [Box.rescale,p.integral x hx,real_inner_smul_left,real_inner_smul_right,
    integral_const_mul,←mul_assoc,mul_comm n m,h]

namespace Box
def radius (b : Box) (j : ℕ) := b.a * 2^j
def decay (b : Box) (σ : ℝ) (j : ℕ) := (b.a/b.radius j)^σ

theorem size (b : Box) (j : ℕ) : b.a ≤ b.radius j := by
  exact le_mul_of_one_le_right b.pos.le (one_le_pow₀ (by norm_num))

theorem radius_pos (b : Box) (j : ℕ) : 0 < b.radius j := b.pos.trans_le (b.size j)

theorem dyadic (b : Box) (σ : ℝ) (j : ℕ) : b.decay σ j = ratio σ ^ j := by
  have ha := b.pos
  have e : b.a/b.radius j = ((2:ℝ)^j)⁻¹ := by unfold radius; field_simp
  rw [decay,e,Real.inv_rpow (by positivity),←Real.rpow_neg (by positivity),ratio,
    ←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_comm (j:ℝ)]
end Box
end Ricci5.Kummer.MovingCap
