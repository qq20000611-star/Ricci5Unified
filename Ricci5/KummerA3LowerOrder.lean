import Ricci5.KummerA3Absorption

/-! # The lower order integral operator on one compact material strip -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open Metric MeasureTheory Ricci5.CapMoments
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {p : Problem X Y Z} {K α C D ε : ℝ}
variable {D P Ω Γ : Type} [PseudoMetricSpace D] [PseudoMetricSpace P] [MeasurableSpace Ω]
    {N : X →L[ℝ] Z}

/-- A fixed-domain formula for the lower-order part. The integration
    variable can include a finite index for the scalar components of
    the value and its first derivatives. Jacobians are included in k.
    On a single truncation these constants may be arbitrarily large. -/
structure IntegralRows (N : X →L[ℝ] Z) (α : ℝ) (D P Ω Γ : Type)
    [PseudoMetricSpace D] [PseudoMetricSpace P] [MeasurableSpace Ω] where
  J : X → D → ℝ
  c : ℝ
  positive : 0 < c
  regular : BoundedJets (fun u : closedBall (0:X) 1 => J u.val) c
  uniform : ∀ r, ∃ K : ℝ, ∀ d, |J r d| ≤ K
  μ : Measure Ω
  finite : μ univ ≠ ⊤
  S : Γ → Set P
  read : Γ → P → Z →ₗ[ℝ] ℝ
  lower : ∀ v B, 0 ≤ B → (∀ i, BoxBound (S i) α (fun x => read i x v) B) → ‖v‖ ≤ c*B
  site : Γ → P → Ω → D
  short : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, ∀ z, dist (site i x z) (site i y z) ≤ dist x y
  k : Γ → P → Ω → ℝ
  coef : ∀ i z, BoxBound (S i) α (fun x => k i x z) c
  meas : ∀ i, ∀ x ∈ S i, AEStronglyMeasurable (k i x) μ
  jets : ∀ i w, ∀ x ∈ S i, AEStronglyMeasurable (fun z => J w (site i x z)) μ
  equation : ∀ i w, ∀ x ∈ S i,
    read i x (N w) = ∫ z, k i x z * J w (site i x z) ∂μ

namespace IntegralRows
variable (a : IntegralRows N α D P Ω Γ)
theorem control (ha : 0 < α) (w v : X) (e : ℝ) (he : 0 < e)
    (u : ∀ x, |a.J w x - a.J v x| ≤ e)
    (g : ∀ x y, |(a.J w x-a.J v x) - (a.J w y-a.J v y)| ≤ e * dist x y^α) :
    ‖N w - N v‖ ≤ a.c * (2*a.c*e*a.μ.real univ) := by
  have hc := a.positive
  refine a.lower _ _ (by positivity) fun i => ?_
  let Q := a.k i
  let F := fun x z => a.J w (a.site i x z) - a.J v (a.site i x z)
  have q (x) (hx : x ∈ a.S i) : AEStronglyMeasurable (Q x) (a.μ.restrict univ) :=
    (a.meas i x hx).restrict
  have field (x) (hx : x ∈ a.S i) : AEStronglyMeasurable (F x) (a.μ.restrict univ) :=
    ((a.jets i w x hx).sub (a.jets i v x hx)).restrict
  have be (z : Ω) : BoxBound (a.S i) α (fun x => F x z) e := by
    constructor
    · intro x _
      exact (Real.norm_eq_abs _).trans_le (u _)
    intro x hx y hy
    rw [Real.norm_eq_abs]
    exact (g _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (a.short i x hx y hy z) ha.le) he.le)
  have b := BoxBound.shell_pairing a.finite hc.le he.le q field
    (.of_forall (a.coef i)) (.of_forall be)
  have : IsFiniteMeasure a.μ := ⟨a.finite.lt_top⟩
  have integrable (r : X) (x) (hx : x ∈ a.S i) :
      Integrable (fun z => Q x z * a.J r (a.site i x z)) a.μ := by
    have bound : ∃ K : ℝ, ∀ d, |a.J r d| ≤ K := by
      exact a.uniform r
    obtain ⟨K,hK⟩ := bound
    apply (integrable_const (μ:=a.μ) (a.c*K)).mono'
      ((a.meas i x hx).mul (a.jets i r x hx))
    exact .of_forall fun z => by
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (a.J _ _)]
      exact mul_le_mul ((a.coef i z).size x hx) (hK _) (abs_nonneg _) hc.le
  have eq (x) (hx : x ∈ a.S i) : a.read i x (N w - N v) =
      ∫ z in univ, inner ℝ (Q x z) (F x z) ∂a.μ := by
    rw [map_sub,a.equation i _ _ hx,a.equation i _ _ hx,
      ←integral_sub (integrable w x hx) (integrable v x hx),setIntegral_univ]
    apply integral_congr_ae
    exact .of_forall fun z => by simp [Q,F,sub_mul,mul_comm]
  constructor
  · intro x hx
    rw [eq x hx]
    exact b.size x hx
  intro x hx y hy
  rw [eq x hx,eq y hy]
  exact b.diff x hx y hy

def first (ha : 0 < α) : FirstOrder N α D where
  sample := a.J
  C := a.c + a.c*(2*a.c*a.μ.real univ)
  pos := by have := a.positive; positivity
  bounded := by
    have hc := a.positive
    have le : a.c ≤ a.c + a.c*(2*a.c*a.μ.real univ) := le_add_of_nonneg_right (by positivity)
    exact ⟨fun i x => (a.regular.1 i x).trans le,fun i x y =>
      (a.regular.2 i x y).trans (mul_le_mul_of_nonneg_right le dist_nonneg)⟩
  control w v e he h g := (a.control ha w v e he h g).trans
    (by linarith only [mul_pos a.positive he])

theorem lower_order [CompactSpace D] (ha : 0 < α) (a : IntegralRows p.N α D P Ω Γ) :
    Lower p α := .samples (a.first ha)
end IntegralRows
end Ricci5.Kummer.MovingCap
