import Ricci5.Coordinates
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Sectional curvature depends continuously on the metric two-jet at a
nondegenerate limiting metric. Points may move with the parameter. -/

noncomputable section
open Filter Topology Matrix
namespace Ricci5

abbrev CoordinateSpace (d : ℕ) := Fin d → ℝ
abbrev CoordinateMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Convergence of a scalar field and all its first spatial derivatives at
the indicated points. Differentiability is needed to use the product rule. -/
structure FirstJetLimit {d : ℕ} {ι : Type*} (L : Filter ι) (x : ι → CoordinateSpace d)
    (p : CoordinateSpace d) (f : ι → CoordinateSpace d → ℝ) (g : CoordinateSpace d → ℝ) : Prop where
  value : Tendsto (fun u => f u (x u)) L (𝓝 (g p))
  diff : ∀ᶠ u in L, DifferentiableAt ℝ (f u) (x u)
  limit_diff : DifferentiableAt ℝ g p
  partial_limit : ∀ k, Tendsto (fun u => LocalMetric.partialDeriv (f u) k (x u)) L
    (𝓝 (LocalMetric.partialDeriv g k p))

namespace FirstJetLimit
variable {d : ℕ} {ι : Type*} {L : Filter ι} {x : ι → CoordinateSpace d} {p : CoordinateSpace d}
  {f h : ι → CoordinateSpace d → ℝ} {g j : CoordinateSpace d → ℝ}

theorem const (L : Filter ι) (x : ι → CoordinateSpace d) (p : CoordinateSpace d) (a : ℝ) :
    FirstJetLimit L x p (fun _ _ => a) (fun _ => a) :=
  ⟨tendsto_const_nhds, .of_forall fun _ => differentiableAt_const _, differentiableAt_const _,
    fun _ => by simp only [LocalMetric.partialDeriv_const]; exact tendsto_const_nhds⟩

private theorem partial_add {a b : CoordinateSpace d → ℝ} {z : CoordinateSpace d}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (k : Fin d) :
    LocalMetric.partialDeriv (fun y => a y+b y) k z =
    LocalMetric.partialDeriv a k z + LocalMetric.partialDeriv b k z := by
  simp only [LocalMetric.partialDeriv, fderiv_fun_add ha hb, ContinuousLinearMap.add_apply]

private theorem partial_sub {a b : CoordinateSpace d → ℝ} {z : CoordinateSpace d}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (k : Fin d) :
    LocalMetric.partialDeriv (fun y => a y-b y) k z =
    LocalMetric.partialDeriv a k z - LocalMetric.partialDeriv b k z := by
  simp only [LocalMetric.partialDeriv, fderiv_fun_sub ha hb, ContinuousLinearMap.sub_apply]

private theorem partial_mul {a b : CoordinateSpace d → ℝ} {z : CoordinateSpace d}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (k : Fin d) :
    LocalMetric.partialDeriv (fun y => a y*b y) k z =
    a z*LocalMetric.partialDeriv b k z + b z*LocalMetric.partialDeriv a k z := by
  simp only [LocalMetric.partialDeriv, fderiv_fun_mul ha hb, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem partial_inv {a : CoordinateSpace d → ℝ} {z : CoordinateSpace d}
    (ha : DifferentiableAt ℝ a z) (hne : a z ≠ 0) (k : Fin d) :
    LocalMetric.partialDeriv (fun y => (a y)⁻¹) k z =
    (-(a z ^ 2)⁻¹)*LocalMetric.partialDeriv a k z := by
  have hd := (hasDerivAt_inv hne).comp_hasFDerivAt z ha.hasFDerivAt
  change (fderiv ℝ (Inv.inv ∘ a) z) _ = _
  rw [hd.fderiv]
  rfl

theorem add (F : FirstJetLimit L x p f g) (H : FirstJetLimit L x p h j) :
    FirstJetLimit L x p (fun u y => f u y+h u y) (fun y => g y+j y) := by
  refine ⟨F.value.add H.value, (F.diff.and H.diff).mono (fun _ q => q.1.add q.2),
    F.limit_diff.add H.limit_diff, ?_⟩
  intro k
  rw [partial_add F.limit_diff H.limit_diff]
  apply ((F.partial_limit k).add (H.partial_limit k)).congr'
  filter_upwards [F.diff, H.diff] with u hu hv
  exact (partial_add hu hv k).symm

theorem sub (F : FirstJetLimit L x p f g) (H : FirstJetLimit L x p h j) :
    FirstJetLimit L x p (fun u y => f u y-h u y) (fun y => g y-j y) := by
  refine ⟨F.value.sub H.value, (F.diff.and H.diff).mono (fun _ q => q.1.sub q.2),
    F.limit_diff.sub H.limit_diff, ?_⟩
  intro k
  rw [partial_sub F.limit_diff H.limit_diff]
  apply ((F.partial_limit k).sub (H.partial_limit k)).congr'
  filter_upwards [F.diff, H.diff] with u hu hv
  exact (partial_sub hu hv k).symm

theorem mul (F : FirstJetLimit L x p f g) (H : FirstJetLimit L x p h j) :
    FirstJetLimit L x p (fun u y => f u y*h u y) (fun y => g y*j y) := by
  refine ⟨F.value.mul H.value, (F.diff.and H.diff).mono (fun _ q => q.1.mul q.2),
    F.limit_diff.mul H.limit_diff, ?_⟩
  intro k
  rw [partial_mul F.limit_diff H.limit_diff]
  apply ((F.value.mul (H.partial_limit k)).add (H.value.mul (F.partial_limit k))).congr'
  filter_upwards [F.diff, H.diff] with u hu hv
  exact (partial_mul hu hv k).symm

theorem inv (F : FirstJetLimit L x p f g) (hn : g p ≠ 0) :
    FirstJetLimit L x p (fun u y => (f u y)⁻¹) (fun y => (g y)⁻¹) := by
  have he : ∀ᶠ u in L, f u (x u) ≠ 0 := F.value.eventually_ne hn
  refine ⟨F.value.inv₀ hn, (F.diff.and he).mono (fun _ q => q.1.inv q.2), F.limit_diff.inv hn, ?_⟩
  intro k
  rw [partial_inv F.limit_diff hn]
  apply (((F.value.pow 2).inv₀ (pow_ne_zero _ hn)).neg.mul (F.partial_limit k)).congr'
  filter_upwards [F.diff, he] with u hu hv
  exact (partial_inv hu hv k).symm

theorem sum {α : Type*} (s : Finset α) {f : α → ι → CoordinateSpace d → ℝ}
    {g : α → CoordinateSpace d → ℝ} (h : ∀ k ∈ s, FirstJetLimit L x p (f k) (g k)) :
    FirstJetLimit L x p (fun u y => ∑ k ∈ s, f k u y) (fun y => ∑ k ∈ s, g k y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L x p 0
  | insert a s hs ih =>
    simpa only [Finset.sum_insert hs] using
      (h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem prod {α : Type*} (s : Finset α) {f : α → ι → CoordinateSpace d → ℝ}
    {g : α → CoordinateSpace d → ℝ} (h : ∀ k ∈ s, FirstJetLimit L x p (f k) (g k)) :
    FirstJetLimit L x p (fun u y => ∏ k ∈ s, f k u y) (fun y => ∏ k ∈ s, g k y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L x p 1
  | insert a s hs ih =>
    simpa only [Finset.prod_insert hs] using
      (h a (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem det {A : ι → CoordinateSpace d → CoordinateMatrix d} {B : CoordinateSpace d → CoordinateMatrix d}
    (h : ∀ i j, FirstJetLimit L x p (fun u y => A u y i j) (fun y => B y i j)) :
    FirstJetLimit L x p (fun u y => (A u y).det) (fun y => (B y).det) := by
  simp_rw [Matrix.det_apply']
  apply sum
  intro σ _
  apply (const L x p _).mul
  exact prod _ fun i _ => h (σ i) i

theorem inv_entry {A : ι → CoordinateSpace d → CoordinateMatrix d} {B : CoordinateSpace d → CoordinateMatrix d}
    (h : ∀ i j, FirstJetLimit L x p (fun u y => A u y i j) (fun y => B y i j))
    (hn : (B p).det ≠ 0) (i j : Fin d) :
    FirstJetLimit L x p (fun u y => (A u y)⁻¹ i j) (fun y => (B y)⁻¹ i j) := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Matrix.adjugate_apply]
  apply ((det h).inv hn).mul
  apply det
  intro k l
  by_cases hk : k=j
  · subst k; simp only [Matrix.updateRow_self]; exact const L x p _
  · simp only [Matrix.updateRow_ne hk]; exact h k l

end FirstJetLimit

/-- All zeroth, first and second metric coefficients converge at the evaluated
points. The first derivatives are actual derivatives of the given metrics. -/
structure MetricTwoJetLimit {d : ℕ} {ι : Type*} (L : Filter ι) (x : ι → CoordinateSpace d)
    (p : CoordinateSpace d) (A : ι → CoordinateSpace d → CoordinateMatrix d)
    (B : CoordinateSpace d → CoordinateMatrix d) : Prop where
  entries : ∀ i j, FirstJetLimit L x p (fun u y => A u y i j) (fun y => B y i j)
  derivatives : ∀ k i j, FirstJetLimit L x p
    (fun u y => LocalMetric.partialDeriv (fun z => A u z i j) k y)
    (fun y => LocalMetric.partialDeriv (fun z => B z i j) k y)

namespace MetricTwoJetLimit
variable {d : ℕ} {ι : Type*} {L : Filter ι} {x : ι → CoordinateSpace d} {p : CoordinateSpace d}
  {A : ι → CoordinateSpace d → CoordinateMatrix d} {B : CoordinateSpace d → CoordinateMatrix d}

theorem christoffel (J : MetricTwoJetLimit L x p A B) (hn : (B p).det ≠ 0) (k i j : Fin d) :
    FirstJetLimit L x p (fun u y => LocalMetric.christoffel (A u) y k i j)
      (fun y => LocalMetric.christoffel B y k i j) := by
  unfold LocalMetric.christoffel
  apply (FirstJetLimit.const L x p _).mul
  apply FirstJetLimit.sum
  intro l _
  exact (FirstJetLimit.inv_entry J.entries hn k l).mul
    (((J.derivatives i j l).add (J.derivatives j i l)).sub (J.derivatives l i j))

theorem riemann (J : MetricTwoJetLimit L x p A B) (hn : (B p).det ≠ 0) (l k i j : Fin d) :
    Tendsto (fun u => LocalMetric.riemann (A u) (x u) l k i j) L
      (𝓝 (LocalMetric.riemann B p l k i j)) := by
  unfold LocalMetric.riemann
  apply (((J.christoffel hn l j k).partial_limit i).sub ((J.christoffel hn l i k).partial_limit j)).add
  apply tendsto_finset_sum
  intro m _
  exact ((J.christoffel hn m j k).value.mul (J.christoffel hn l i m).value).sub
    ((J.christoffel hn m i k).value.mul (J.christoffel hn l j m).value)

theorem sectional (J : MetricTwoJetLimit L x p A B) (hn : (B p).det ≠ 0) (i j : Fin d)
    (hplane : B p i i*B p j j - (B p i j)^2 ≠ 0) :
    Tendsto (fun u => LocalMetric.coordinateSectional (A u) (x u) i j) L
      (𝓝 (LocalMetric.coordinateSectional B p i j)) := by
  unfold LocalMetric.coordinateSectional
  apply Filter.Tendsto.div _ _ hplane
  · exact tendsto_finset_sum _ fun l _ => (J.entries i l).value.mul (J.riemann hn l j i j)
  · exact ((J.entries i i).value.mul (J.entries j j).value).sub ((J.entries i j).value.pow 2)

end MetricTwoJetLimit
end Ricci5
