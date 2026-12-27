import Ricci5.KummerAveragingDiagonal

/-! # Uniform Hölder estimates for integrals with a moving positive majorant -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → Y → X → ℝ} {P : ℕ → X → ℝ} {S : ℕ → Set X}

theorem division {b w : ℝ} (h : |b / w| ≤ M) (u : 0 < w) : |b| ≤ M*w := by
  rwa [abs_div,abs_of_pos u,div_le_iff₀ u] at h

theorem estimate [Nonempty X] (u : Escapes p) (h : ∀ᶠ i in p, ∀ᵐ x ∂μ, x ∈ S i)
    (g : ∀ᶠ v in joint p T z, Integrable (F v.1 v.2) μ)
    (d : ∀ᶠ i in p, Integrable (P i) μ ∧ (∫ x, P i x ∂μ) = M ∧ ∀ x ∈ S i, 0 < P i x)
    (a : ∀ x : ℕ → X, (∀ᶠ i in p, x i ∈ S i) →
      Controlled p T α (fun i y => F i y (x i) / P i (x i)) z) :
    Controlled p T α (fun i y => ∫ x, F i y x ∂μ) z := by
  obtain ⟨B,b,f⟩ := lift (S:=S) (F:=fun i x y => F i y x/P i x) u a
  obtain ⟨A,v,D,k,j⟩ := Filter.mem_prod_iff.mp g
  refine ⟨_,inter_mem k (cell_mem b),B*|M|,by positivity,?_⟩
  filter_upwards [h,d,f,v] with i e w q l
  have m {y} (p : y ∈ D ∩ cell T z B) : Integrable (F i y) μ := @j (i,y) ⟨l,p.1⟩
  constructor
  · intro y r
    refine (Transverse.bounded_integral (M:=B) w.1 ?_).trans ?_
    · filter_upwards [e] with x t using division ((q x t).1 y r.2) (w.2.2 x t)
    rw [w.2.1]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) b.le
  intro y r y' r' s p₀ a₀
  rw [← integral_sub (m r') (m r)]
  refine (Transverse.bounded_integral (M:=B*s^α) w.1 ?_).trans ?_
  · filter_upwards [e] with x t
    apply division _ (w.2.2 x t)
    rw [sub_div]
    exact (q x t).2 r.2 r'.2 p₀ a₀
  rw [w.2.1,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) b.le)
    (by positivity)

end Ricci5.Averaging
