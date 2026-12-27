import Ricci5.KummerEntryConnection
import Ricci5.KummerMovingJetBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In addition to moving two-jet convergence one needs only a
uniform Hölder seminorm of the second derivatives, or a bound on the
third derivatives. No bounds on the Christoffel symbols are assumed. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
namespace MetricBounds
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {m : MetricField} {α t L : ℝ} {S : Set E} {p x : E}

variable {K : ℝ} {Ω : Set E} {g : ℕ → MetricField}

def HessianTest (m : MetricField) (S : Set E) (α K : ℝ) : Prop :=
  (∀ x∈S, ∀ i j, ContDiffAt ℝ 2 (fun z => m z i j) x) ∧
    ∀ i j k a, HolderOn (D (D (fun z => m z i j) k) a) S α K

def LocalHessians (Ω : Set E) (α : ℝ) (g : ℕ → MetricField) : Prop :=
  ∀ p∈Ω, ∃ s K : ℝ, 0<s ∧ 0≤K ∧ ∀ᶠ n in atTop, HessianTest (g n) (closedBall p s) α K

structure ThirdAt (m : MetricField) (x : E) (K : ℝ) : Prop where
  smooth : ∀ i j, ContDiffAt ℝ 3 (fun z => m z i j) x
  bound : ∀ i j k a b, |D (D (D (fun z => m z i j) k) a) b x|≤K

def LocalThird (Ω : Set E) (g : ℕ → MetricField) : Prop :=
  ∀ p∈Ω, ∃ s K : ℝ, 0<s ∧ 0≤K ∧ ∀ᶠ n in atTop, ∀ x∈closedBall p s, ThirdAt (g n) x K

theorem third_diff {f : E → ℝ} (h : ContDiffAt ℝ 3 f x) (k a : I) :
    DifferentiableAt ℝ (D (D f k) a) x := by
  have d : ContDiffAt ℝ 2 (D f k) x :=
    (h.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const
  exact SpatialJet.partial_differentiable d a

theorem LocalThird.hessians (h : LocalThird Ω g) (hb : α≤1) :
    LocalHessians Ω α g := by
  intro o ho
  obtain ⟨s,N,hs,hn,H⟩ := h o ho
  let r := min s (1/2)
  have hr : 0<r := lt_min hs (by norm_num)
  have inc : closedBall o r ⊆ closedBall o s := closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨r,4*N,hr,by positivity,?_⟩
  filter_upwards [H] with n he
  have ok : ∀ x∈closedBall o r, ThirdAt (g n) x N := fun _ hx => he _ (inc hx)
  refine ⟨fun x hx i j => ((ok x hx).smooth i j).of_le (by norm_num),?_⟩
  intro i j k a x hx y hy
  have le : ‖x-y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    have small : r≤1/2 := min_le_right _ _
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hy,dist_triangle_right x y o]
  have d := (convex_closedBall o r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => third_diff ((ok z hz).smooth i j) k a)
    (fun z hz => scalar_derivative_bound _ hn ((ok z hz).bound i j k a)) hy hx
  rw [Real.norm_eq_abs] at d
  exact d.trans (mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_le_one (norm_nonneg _) le hb) (by positivity))

theorem entry_boxes (ha : 0≤α) (hb : α≤1) (ht : 0<t) (hs : t≤1/2)
    (hL : 0≤L) (low : ∀ x∈closedBall p t, LowerBounds m x L)
    (hh : ∀ i j k a, HolderOn (D (D (fun z => m z i j) k) a) (closedBall p t) α K) :
    EntryBoxes m (closedBall p t) t α (max (4*L) K) := by
  refine ⟨fun i j => (box_first ha hb ht hs hL
    (f:=fun z => (m z)⁻¹ i j) (fun z hz => (low z hz i j).1)).mono (le_max_left _ _),
    fun i j k => (box_first ha hb ht hs hL
    (f:=D (fun z => m z i j) k) (fun z hz => (low z hz i j).2 k)).mono (le_max_left _ _),?_⟩
  intro i j k a
  refine ⟨le_trans (by positivity : 0≤4*L) (le_max_left _ _),
    fun x hx => ((low x hx i j).2 k).2.2 a |>.trans ((by linarith : L≤4*L).trans (le_max_left _ _)),?_⟩
  intro x hx y hy
  have h1 := Real.rpow_le_one ht.le (by linarith) ha
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((hh i j k a x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)))

end MetricBounds
end Physical
end Ricci5.Kummer.Concentration
