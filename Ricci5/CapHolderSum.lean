import Ricci5.CapParabolicHolder
import Ricci5.CapGeometricDefect

/-! Hölder estimates for shell sums on a rescaled axial box. Both
the absolute value and the differences are summed before the
three-by-three inverse is applied. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator RealInnerProductSpace
namespace Ricci5.CapMoments
open Ricci5.PeriodMoments

variable {P V : Type*} [PseudoMetricSpace P] [NormedAddCommGroup V]
    {S : Set P} {α B C : ℝ} {f g : P → V}

/-- Each radius is an upper bound on the maximum of the supremum norm
and Hölder seminorm. The points are in rescaled axial coordinates. -/
structure BoxBound (S : Set P) (α : ℝ) (f : P → V) (B : ℝ) : Prop where
  size : ∀ x∈S, ‖f x‖≤B
  diff : ∀ x∈S, ∀ y∈S, ‖f x-f y‖≤B*dist x y^α

namespace BoxBound
theorem mono (h : BoxBound S α f B) (le : B≤C) : BoxBound S α f C where
  size x hx := (h.size x hx).trans le
  diff x hx y hy := (h.diff x hx y hy).trans (mul_le_mul_of_nonneg_right le (by positivity))

theorem add (h : BoxBound S α f B) (k : BoxBound S α g C) :
    BoxBound S α (fun x => f x+g x) (B+C) where
  size x hx := (norm_add_le _ _).trans (add_le_add (h.size x hx) (k.size x hx))
  diff x hx y hy := by
    rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.diff x hx y hy) (k.diff x hx y hy))

theorem sum [CompleteSpace V] {F : ℕ → P → V} {b : ℕ → ℝ} (hb : HasSum b B)
    (h : ∀ j, BoxBound S α (F j) (b j)) :
    BoxBound S α (fun x => ∑' j, F j x) B := by
  have sumNorm (x) (hx : x∈S) : Summable (fun j => ‖F j x‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (h j).size x hx) hb.summable
  have hs (x) (hx : x∈S) : Summable (fun j => F j x) := (sumNorm x hx).of_norm
  constructor
  · intro x hx
    exact (norm_tsum_le_tsum_norm (sumNorm x hx)).trans
      (hasSum_le (fun j => (h j).size x hx) (sumNorm x hx).hasSum hb)
  · intro x hx y hy
    rw [←(hs x hx).tsum_sub (hs y hy)]
    have hn : Summable (fun j => ‖F j x-F j y‖) :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (h j).diff x hx y hy) (hb.mul_right _).summable
    exact (norm_tsum_le_tsum_norm hn).trans
      (hasSum_le (fun j => (h j).diff x hx y hy) hn.hasSum (hb.mul_right _))

theorem solve {A : P → PeriodMatrix} {b : P → Coeff} {K L : ℝ}
    (h : BoxBound S α b B) (hK : 0≤K) (hL : 0≤L)
    (hd : ∀ x∈S, (A x).det≠0) (inv : ∀ x∈S, ‖(A x)⁻¹‖≤K)
    (gram : ∀ x∈S, ∀ y∈S, ‖A x-A y‖≤L*dist x y^α) :
    BoxBound S α (fun x => multipliers (A x) (b x)) ((K+K^2*L)*B) where
  size x hx := by
    apply (multipliers_norm _ _).trans
    exact mul_le_mul ((inv x hx).trans (le_add_of_nonneg_right (by positivity)))
      (h.size _ hx) (norm_nonneg _) (by positivity)
  diff x hx y hy := by
    apply (multipliers_difference (hd x hx) (hd y hy) (inv x hx) (inv y hy) _ _).trans
    calc
      _ ≤ K*(B*dist x y^α)+K^2*(L*dist x y^α)*B :=
        add_le_add (mul_le_mul_of_nonneg_left (h.diff x hx y hy) hK)
          (mul_le_mul (mul_le_mul_of_nonneg_left (gram x hx y hy) (sq_nonneg _))
            (h.size _ hy) (norm_nonneg _) (by positivity))
      _ = _ := by ring

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} {R : Set X}

theorem shell_pairing {q w : P → X → E} {Q W : ℝ}
    (vol : μ R≠⊤) (hQ : 0≤Q) (hW : 0≤W)
    (mq : ∀ x∈S, AEStronglyMeasurable (q x) (μ.restrict R))
    (mw : ∀ x∈S, AEStronglyMeasurable (w x) (μ.restrict R))
    (hq : ∀ᵐ v ∂μ.restrict R, BoxBound S α (fun x => q x v) Q)
    (hw : ∀ᵐ v ∂μ.restrict R, BoxBound S α (fun x => w x v) W) :
    BoxBound S α (fun x => ∫ v in R, ⟪q x v,w x v⟫ ∂μ) (2*Q*W*μ.real R) := by
  have b (x) (hx : x∈S) : ∀ᵐ v ∂μ.restrict R, ‖⟪q x v,w x v⟫‖≤Q*W := by
    filter_upwards [hq,hw] with v aq aw
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (aq.size x hx) (aw.size x hx) (norm_nonneg _) hQ)
  have integ (x) (hx : x∈S) : IntegrableOn (fun v => ⟪q x v,w x v⟫) R μ :=
    (integrableOn_const (C:=Q*W) vol).mono' ((mq _ hx).inner (mw _ hx)) (b _ hx)
  constructor
  · intro x hx
    refine (norm_setIntegral_le_of_norm_le_const_ae vol.lt_top (b _ hx)).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hQ hW]) measureReal_nonneg
  · intro x hx y hy
    rw [←integral_sub (integ _ hx) (integ _ hy)]
    have e : 2*Q*W*μ.real R*dist x y^α=(2*Q*W*dist x y^α)*μ.real R := by ring
    rw [e]
    apply norm_setIntegral_le_of_norm_le_const_ae vol.lt_top
    filter_upwards [hq,hw] with v aq aw
    have id : ⟪q x v,w x v⟫-⟪q y v,w y v⟫ =
        ⟪q x v-q y v,w x v⟫+⟪q y v,w x v-w y v⟫ := by rw [inner_sub_left,inner_sub_right]; ring
    rw [id]
    calc
      _ ≤ ‖⟪q x v-q y v,w x v⟫‖+‖⟪q y v,w x v-w y v⟫‖ := norm_add_le _ _
      _ ≤ (Q*dist x y^α)*W+Q*(W*dist x y^α) :=
        add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul (aq.diff x hx y hy)
          (aw.size x hx) (norm_nonneg _) (by positivity)))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul (aq.size y hy)
            (aw.diff x hx y hy) (norm_nonneg _) hQ))
      _ = _ := by ring

end BoxBound
end Ricci5.CapMoments
