import Ricci5.FirstKind
import Ricci5.KummerRoughFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Four-dimensional Jacobians and metric changes on a Kummer patch.
The pullback identity is local, so chart maps may be extended arbitrarily
outside their domains. -/

noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open Ricci5.LocalMetric (partialDeriv christoffel RegularAt partial_germ_eq partial_sum_at
  partial_mul_at metric_derivative lower_gamma firstKind real_metric_symm)

def matD (A : MetricField) (i : I) (x : E) : Square :=
  fun k l => partialDeriv (fun y => A y k l) i x
def EntryDiff (A : MetricField) (x : E) : Prop :=
  ∀ k l, DifferentiableAt ℝ (fun y => A y k l) x
def jac (F : E → E) (x : E) : Square :=
  fun a i => partialDeriv (fun y => F y a) i x
def connectionMatrix (g : MetricField) (i : I) (x : E) : Square :=
  fun l k => christoffel g x l i k

variable {g h A B : MetricField} {F : E → E} {x : E}

theorem matD_congr (he : A =ᶠ[𝓝 x] B) (i : I) : matD A i x = matD B i x := by
  ext k l
  exact partial_germ_eq (he.mono fun y hy => congrArg (fun M : Square => M k l) hy) i

theorem EntryDiff.add (ha : EntryDiff A x) (hb : EntryDiff B x) : EntryDiff (fun y => A y+B y) x :=
  fun k l => (ha k l).add (hb k l)
theorem EntryDiff.mul (ha : EntryDiff A x) (hb : EntryDiff B x) : EntryDiff (fun y => A y*B y) x := by
  intro k l
  change DifferentiableAt ℝ (fun y => ∑ j, A y k j * B y j l) x
  exact DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ => (ha k j).mul (hb j l))
theorem EntryDiff.transpose (ha : EntryDiff A x) : EntryDiff (fun y => (A y)ᵀ) x :=
  fun k l => ha l k

theorem matD_add (ha : EntryDiff A x) (hb : EntryDiff B x) (i : I) :
    matD (fun y => A y+B y) i x = matD A i x + matD B i x := by
  ext k l
  simp only [matD, Matrix.add_apply, partialDeriv, fderiv_fun_add (ha k l) (hb k l),
    _root_.add_apply]

theorem matD_mul (ha : EntryDiff A x) (hb : EntryDiff B x) (i : I) :
    matD (fun y => A y*B y) i x = matD A i x * B x + A x * matD B i x := by
  ext k l
  simp only [matD, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  rw [partial_sum_at (f := fun j y => A y k j*B y j l) (fun j => (ha k j).mul (hb j l))]
  exact Finset.sum_congr rfl fun j _ => partial_mul_at (ha k j) (hb j l) i

theorem matD_transpose (A : MetricField) (i : I) (x : E) :
    matD (fun y => (A y)ᵀ) i x = (matD A i x)ᵀ := rfl

theorem partial_comp {f : E → ℝ} (hf : DifferentiableAt ℝ f (F x))
    (hF : DifferentiableAt ℝ F x) (i : I) :
    partialDeriv (fun y => f (F y)) i x = ∑ a, jac F x a i * partialDeriv f a (F x) := by
  let v := fderiv ℝ F x (Pi.single i 1)
  have he (a : I) : jac F x a i = v a := by
    have ha := (hasFDerivAt_apply (𝕜 := ℝ) a (F x)).comp x hF.hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] ℝ => L (Pi.single i 1)) ha.fderiv
  have hv : v = ∑ a, v a • (Pi.single a 1 : E) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ (f ∘ F) x _ = _
  rw [(hf.hasFDerivAt.comp x hF.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (F x) v = _
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, partialDeriv, he]

theorem partial_contDiff {f : E → ℝ} {m n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hm : m+1 ≤ n) (i : I) : ContDiffAt ℝ m (partialDeriv f i) x := by
  exact (hf.fderiv_right (m := (m : WithTop ℕ∞)) (by exact_mod_cast hm)).clm_apply contDiffAt_const

theorem jac_smooth (hf : ContDiffAt ℝ 3 F x) (k l : I) :
    ContDiffAt ℝ 2 (fun y => jac F y k l) x :=
  partial_contDiff (n := 3) ((contDiffAt_pi.mp hf) k) (by decide) l

/-- Metric compatibility expressed as a matrix equation for a coordinate direction. -/
theorem metricMatrix_derivative (hg : RegularAt g x) (i : I) :
    matD g i x = (connectionMatrix g i x)ᵀ * g x + g x * connectionMatrix g i x := by
  ext k l
  change partialDeriv (fun y => g y k l) i x = _ + _
  rw [metric_derivative hg]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, connectionMatrix]
  rw [lower_gamma hg.at_point]
  calc
    _ = firstKind g x l i k + firstKind g x k i l := add_comm _ _
    _ = _ := by
      congr 1
      rw [← lower_gamma hg.at_point]
      exact Finset.sum_congr rfl fun a _ => by rw [real_metric_symm hg.at_point l a, mul_comm]

/-- On a chart overlap, the source metric is the pullback of the target metric. -/
structure MetricChangeAt (g h : MetricField) (F : E → E) (x : E) : Prop where
  source : RegularAt g x
  target : RegularAt h (F x)
  smooth : ContDiffAt ℝ 3 F x
  metric : g =ᶠ[𝓝 x] fun y => (jac F y)ᵀ * h (F y) * jac F y

theorem MetricChangeAt.near (c : MetricChangeAt g h F x) :
    ∀ᶠ y in 𝓝 x, MetricChangeAt g h F y := by
  filter_upwards [c.source.near, c.smooth.continuousAt.eventually c.target.near,
    c.smooth.eventually (by norm_num), eventually_eventually_nhds.mpr c.metric] with y hs ht hf he
  exact ⟨hs, ht, hf, he⟩

set_option maxRecDepth 4096 in
theorem MetricChangeAt.jac_unit (c : MetricChangeAt g h F x) : IsUnit (jac F x).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have he : (g x).det = ((jac F x)ᵀ * h (F x) * jac F x).det :=
    congrArg Matrix.det c.metric.eq_of_nhds
  have hn : (g x).det ≠ 0 := c.source.at_point.det_pos.ne'
  apply hn
  exact he.trans (by rw [Matrix.det_mul, hz, mul_zero])

end Ricci5.Kummer.Schauder.SecondOrder.Change
