import Ricci5.CoreJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The fully covariant Riemann tensor in terms of Christoffel symbols of the
first kind. Only a germ of a positive definite C² metric is used. -/

noncomputable section
open Filter Topology Matrix
namespace Ricci5.LocalMetric

variable {d : ℕ}

structure RegularAt (g : CoordinateSpace d → CoordinateMatrix d) (x : CoordinateSpace d) : Prop where
  positive : ∀ᶠ y in 𝓝 x, (g y).PosDef
  smooth : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x

theorem real_metric_symm {n : Type*} [Fintype n] {G : Matrix n n ℝ} (hg : G.PosDef) (i j : n) :
    G i j = G j i := by simpa using (hg.isHermitian.apply j i)

theorem RegularAt.at_point {g : CoordinateSpace d → CoordinateMatrix d} {x : CoordinateSpace d}
    (h : RegularAt g x) : (g x).PosDef := h.positive.self_of_nhds

theorem RegularAt.near {g : CoordinateSpace d → CoordinateMatrix d} {x : CoordinateSpace d}
    (h : RegularAt g x) : ∀ᶠ y in 𝓝 x, RegularAt g y := by
  have hs := eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => (h.smooth i j).eventually (by norm_num)))
  filter_upwards [eventually_eventually_nhds.mpr h.positive, hs] with y hy hxy
  exact ⟨hy, hxy⟩

def firstKind (g : CoordinateSpace d → CoordinateMatrix d) (x : CoordinateSpace d) (p i j : Fin d) : ℝ :=
  (1/2 : ℝ) * (partialDeriv (fun y => g y j p) i x +
    partialDeriv (fun y => g y i p) j x - partialDeriv (fun y => g y i j) p x)

def lowered (g : CoordinateSpace d → CoordinateMatrix d) (x : CoordinateSpace d) (p k i j : Fin d) : ℝ :=
  ∑ l, g x p l * riemann g x l k i j

def dualPair {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℝ) (u v : n → ℝ) : ℝ :=
  u ⬝ᵥ (G⁻¹ *ᵥ v)

theorem dualPair_symm {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ}
    (h : G.PosDef) (u v : n → ℝ) : dualPair G u v = dualPair G v u := by
  unfold dualPair
  rw [dotProduct_mulVec, dotProduct_comm]
  congr 1
  ext k
  apply Finset.sum_congr rfl
  intro j _
  change u j * G⁻¹ j k = G⁻¹ k j * u j
  rw [real_metric_symm h.inv j k, mul_comm]

variable {g : CoordinateSpace d → CoordinateMatrix d} {x : CoordinateSpace d}
local notation "D" => partialDeriv
local notation "Γ" => christoffel

theorem partial_germ_eq {f h : CoordinateSpace d → ℝ} {p : CoordinateSpace d}
    (he : f =ᶠ[𝓝 p] h) (i : Fin d) : D f i p = D h i p :=
  congrArg (fun A : CoordinateSpace d →L[ℝ] ℝ => A (Pi.single i 1)) he.fderiv_eq

theorem partial_mul_at {f h : CoordinateSpace d → ℝ} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (i : Fin d) :
    D (fun y => f y*h y) i x = D f i x*h x + f x*D h i x := by
  simp only [partialDeriv, fderiv_fun_mul hf hh, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem partial_sum_at {α : Type*} [Fintype α] {f : α → CoordinateSpace d → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (f a) x) (i : Fin d) :
    D (fun y => ∑ a, f a y) i x = ∑ a, D (f a) i x := by
  simp only [partialDeriv, fderiv_fun_sum (fun a _ => hf a), ContinuousLinearMap.sum_apply]

theorem gamma_vec (g : CoordinateSpace d → CoordinateMatrix d) (x : CoordinateSpace d) (i j : Fin d) :
    (fun k => Γ g x k i j) = (g x)⁻¹ *ᵥ (fun p => firstKind g x p i j) := by
  ext k
  simp only [christoffel, firstKind, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem lower_gamma (h : (g x).PosDef) (p i j : Fin d) :
    ∑ l, g x p l * Γ g x l i j = firstKind g x p i j := by
  change (g x *ᵥ (fun l => Γ g x l i j)) p = _
  rw [gamma_vec, Matrix.mulVec_mulVec, (g x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.one_mulVec]

private theorem partial_symm (h : RegularAt g x) (i j k : Fin d) :
    D (fun y => g y i j) k x = D (fun y => g y j i) k x :=
  partial_germ_eq (h.positive.mono fun _ hy => real_metric_symm hy i j) k

theorem firstKind_symmetric (h : RegularAt g x) (p i j : Fin d) :
    firstKind g x p i j = firstKind g x p j i := by
  unfold firstKind
  rw [partial_symm h i j p, add_comm]

theorem metric_derivative (h : RegularAt g x) (i p l : Fin d) :
    D (fun y => g y p l) i x = firstKind g x p i l + firstKind g x l i p := by
  unfold firstKind
  rw [partial_symm h l p i]
  ring

theorem firstKind_diff (h : RegularAt g x) (p i j : Fin d) :
    DifferentiableAt ℝ (fun y => firstKind g y p i j) x :=
  (((SpatialJet.partial_differentiable (h.smooth j p) i).add
    (SpatialJet.partial_differentiable (h.smooth i p) j)).sub
    (SpatialJet.partial_differentiable (h.smooth i j) p)).const_mul _

theorem RegularAt.constantJets (h : RegularAt g x) :
    MetricTwoJetLimit (pure ()) (fun _ => x) x (fun _ => g) g := by
  constructor
  · intro k m
    have hf := (h.smooth k m).differentiableAt (by norm_num)
    exact ⟨tendsto_const_nhds, .of_forall fun _ => hf, hf, fun _ => tendsto_const_nhds⟩
  · intro l k m
    have hf := SpatialJet.partial_differentiable (h.smooth k m) l
    exact ⟨tendsto_const_nhds, .of_forall fun _ => hf, hf, fun _ => tendsto_const_nhds⟩

theorem gamma_diff (h : RegularAt g x) (p i j : Fin d) :
    DifferentiableAt ℝ (fun y => Γ g y p i j) x :=
  (h.constantJets.christoffel h.at_point.det_pos.ne' p i j).limit_diff

private theorem differentiated_lowering (h : RegularAt g x) (i p j k : Fin d) :
    D (fun y => firstKind g y p j k) i x =
      (∑ l, D (fun y => g y p l) i x * Γ g x l j k) +
      ∑ l, g x p l * D (fun y => Γ g y l j k) i x := by
  have he : (fun y => firstKind g y p j k) =ᶠ[𝓝 x] fun y => ∑ l, g y p l * Γ g y l j k :=
    h.positive.mono fun _ hy => (lower_gamma hy p j k).symm
  have hg (l : Fin d) := (h.smooth p l).differentiableAt (by norm_num)
  rw [partial_germ_eq he, partial_sum_at (f := fun l y => g y p l * Γ g y l j k)
    (fun l => (hg l).mul (gamma_diff h l j k))]
  simp_rw [partial_mul_at (hg _) (gamma_diff h _ j k), Finset.sum_add_distrib]

private theorem contract_product (h : (g x).PosDef) (p i : Fin d) (b : Fin d → ℝ) :
    (∑ l, g x p l * ∑ m, b m * Γ g x l i m) = ∑ m, b m * firstKind g x p i m := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← lower_gamma h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem metric_correction (h : RegularAt g x) (p i j k : Fin d) :
    (∑ l, D (fun y => g y p l) i x * Γ g x l j k) - (∑ l, Γ g x l j k * firstKind g x p i l) =
      dualPair (g x) (fun l => firstKind g x l i p) (fun l => firstKind g x l j k) := by
  rw [dualPair, ← gamma_vec, dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [metric_derivative h i p l]
  ring

theorem lowered_formula (h : RegularAt g x) (p k i j : Fin d) :
    lowered g x p k i j =
      D (fun y => firstKind g y p j k) i x - D (fun y => firstKind g y p i k) j x -
      dualPair (g x) (fun l => firstKind g x l i p) (fun l => firstKind g x l j k) +
      dualPair (g x) (fun l => firstKind g x l j p) (fun l => firstKind g x l i k) := by
  simp only [lowered, riemann, Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib,
    contract_product h.at_point]
  linarith only [differentiated_lowering h i p j k, differentiated_lowering h j p i k,
    metric_correction h p i j k, metric_correction h p j i k]

theorem lowered_skew_last (h : RegularAt g x) (p k i j : Fin d) :
    lowered g x p k i j = -lowered g x p k j i := by
  rw [lowered_formula h, lowered_formula h]
  ring

private theorem derivative_compatibility (h : RegularAt g x) (p k i j : Fin d) :
    D (fun y => firstKind g y p j k) i x + D (fun y => firstKind g y k j p) i x =
      D (D (fun y => g y p k) j) i x := by
  have he := h.near.mono fun _ hy => (metric_derivative hy j p k).symm
  rw [← partial_germ_eq he]
  simp only [partialDeriv, fderiv_fun_add (firstKind_diff h p j k) (firstKind_diff h k j p),
    ContinuousLinearMap.add_apply]

theorem partials_commute {f : CoordinateSpace d → ℝ} (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    D (D f j) i x = D (D f i) j x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (k l : Fin d) : D (D f l) k x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    unfold partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

theorem lowered_skew_first (h : RegularAt g x) (p k i j : Fin d) :
    lowered g x p k i j = -lowered g x k p i j := by
  rw [lowered_formula h, lowered_formula h]
  rw [dualPair_symm h.at_point (fun l => firstKind g x l i k) (fun l => firstKind g x l j p),
    dualPair_symm h.at_point (fun l => firstKind g x l j k) (fun l => firstKind g x l i p)]
  linarith only [derivative_compatibility h p k i j, derivative_compatibility h p k j i,
    partials_commute (h.smooth p k) i j]

end Ricci5.LocalMetric
