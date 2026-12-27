import Ricci5.CapMomentLimits
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A finite family of decaying transverse modes separates the stationary
kernel. The input moments are those of the rescaled sequence, not of its
limit. Varying Jacobians can be absorbed in the test fields. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace Ricci5.CapMoments
variable {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} {q w : X → E}

structure MaterialLimit (μ : Measure X) (q w : X → E) where
  S : ℕ → Set X
  measurable : ∀ k, MeasurableSet (S k)
  disjoint : Pairwise (Disjoint on S)
  cover : (⋃ k, S k)=univ
  tests : ℕ → X → E
  fields : ℕ → X → E
  σ : ℝ
  Q : ℝ
  W : ℝ
  V : ℝ
  decay : 0<σ
  test_bound : 0≤Q
  field_bound : 0≤W
  bounds : ∀ n, ShellBounds μ S (tests n) (fields n) σ Q W V
  test_limit : ∀ k, ∀ᵐ x ∂μ.restrict (S k), Tendsto (fun n => tests n x) atTop (𝓝 (q x))
  field_limit : ∀ k, ∀ᵐ x ∂μ.restrict (S k), Tendsto (fun n => fields n x) atTop (𝓝 (w x))
  constraint : ∀ n, ∫ x, ⟪tests n x, fields n x⟫ ∂μ = 0

theorem MaterialLimit.integrable (a : MaterialLimit μ q w) :
    Integrable (fun x => ⟪q x,w x⟫) μ := by
  have h := bounds_of_local_convergence a.bounds a.test_limit a.field_limit
  simpa [a.cover] using! h.integrable_union a.decay a.test_bound a.field_bound

theorem MaterialLimit.zero (a : MaterialLimit μ q w) : ∫ x, ⟪q x,w x⟫ ∂μ = 0 := by
  have h := zero_limit_of_local_fields a.measurable a.disjoint μ a.tests a.fields q w
    a.decay a.test_bound a.field_bound a.bounds a.test_limit a.field_limit
    (fun n => by simpa [a.cover] using! a.constraint n)
  simpa [a.cover] using! h

variable [TopologicalSpace X] [μ.IsOpenPosMeasure] [Fintype ι]

theorem modes_separate {Z : ι → X → E} (cont : Continuous w)
    (inSpan : ∃ r : ι → ℝ, ∀ x, w x=∑ i, r i • Z i x)
    (hi : ∀ i, Integrable (fun x => ⟪Z i x,w x⟫) μ)
    (hz : ∀ i, ∫ x, ⟪Z i x,w x⟫ ∂μ=0) : w=0 := by
  obtain ⟨r,rep⟩ := inSpan
  let F := fun i x => r i * ⟪Z i x,w x⟫
  have hF (i : ι) (_ : i∈Finset.univ) : Integrable (F i) μ := (hi i).const_mul _
  have ident : (fun x => ‖w x‖^2)=(fun x => ∑ i, F i x) := by
    funext x
    rw [←real_inner_self_eq_norm_sq]
    calc
      _ = ⟪∑ i, r i • Z i x,w x⟫ := by rw [←rep x]
      _ = _ := by simp only [sum_inner,real_inner_smul_left,F]
  have integrable : Integrable (fun x => ‖w x‖^2) μ := by
    rw [ident]
    exact integrable_finsetSum _ hF
  have zero : ∫ x, ‖w x‖^2 ∂μ=0 := by
    rw [ident,integral_finsetSum _ hF]
    simp only [F,integral_const_mul,hz,mul_zero,Finset.sum_const_zero]
  have ae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) integrable).mp zero
  apply Measure.eq_of_ae_eq (μ:=μ) _ cont continuous_const
  filter_upwards [ae] with x hx
  change ‖w x‖^2=0 at hx
  simpa using! hx

theorem material_kernel_zero {Z : ι → X → E} (cont : Continuous w)
    (inSpan : ∃ r : ι → ℝ, ∀ x, w x=∑ i, r i • Z i x)
    (limits : ∀ i, MaterialLimit μ (Z i) w) : w=0 :=
  modes_separate (μ:=μ) (Z:=Z) cont inSpan (fun i => (limits i).integrable) (fun i => (limits i).zero)

end Ricci5.CapMoments
