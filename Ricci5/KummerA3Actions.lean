import Ricci5.KummerA3Boxes

/-! # Hölder matrix action in norming charts, for the Gram inverse and injection -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments
variable {P X Y V W : Type*} [PseudoMetricSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α K L B : ℝ} {S : Set P}

theorem holder_action {A : P → V →L[ℝ] W} {u : P → V}
    (hk : 0 ≤ K) (hl : 0 ≤ L) (a : BoxBound S α A K) (v : BoxBound S α u L) :
    BoxBound S α (fun x => A x (u x)) (2*K*L) := by
  constructor
  · intro x hx
    exact ((A x).le_of_opNorm_le_of_le (a.size x hx) (v.size x hx)).trans
      (by nlinarith)
  · intro x hx y hy
    have eq : A x (u x) - A y (u y) = (A x - A y) (u x) + A y (u x-u y) := by
      simp only [sub_apply,map_sub]
      abel
    rw [eq]
    refine (norm_add_le _ _).trans ((add_le_add
      ((A x - A y).le_of_opNorm_le_of_le (a.diff x hx y hy) (v.size x hx))
      ((A y).le_of_opNorm_le_of_le (a.size y hy) (v.diff x hx y hy))).trans_eq ?_)
    ring

/-- Output charts can be axial or space-time boxes. In the latter
    case the input rows are pulled back by axial projection with the
    ratio of source and multiplier amplitudes. Boxes disjoint from the
    mode supports have zero matrix and can use zero rows. -/
structure Action (M : X →L[ℝ] Y) (α K : ℝ) where
  P : Type
  [metric : PseudoMetricSpace P]
  V : Type
  [normV : NormedAddCommGroup V]
  [spaceV : NormedSpace ℝ V]
  W : Type
  [normW : NormedAddCommGroup W]
  [spaceW : NormedSpace ℝ W]
  Γ : Type
  box : Γ → Set P
  input : Γ → X → P → V
  output : Γ → Y → P → W
  matrix : Γ → P → V →L[ℝ] W
  N : ℝ
  D : ℝ
  L : ℝ
  nn : 0 ≤ N
  dn : 0 ≤ D
  ln : 0 ≤ L
  cost : N * (2 * D * L) ≤ K
  source : ∀ γ v, BoxBound (box γ) α (input γ v) (L * ‖v‖)
  coefficient : ∀ γ, BoxBound (box γ) α (matrix γ) D
  rows : ∀ γ v, ∀ x ∈ box γ, output γ (M v) x = matrix γ x (input γ v x)
  norming : ∀ w C, 0 ≤ C → (∀ γ, BoxBound (box γ) α (output γ w) C) → ‖w‖ ≤ N*C

theorem Action.bound {M : X →L[ℝ] Y} (a : Action M α K) (hk : 0 ≤ K) :
    ‖M‖ ≤ K := by
  let := a.metric
  let := a.normV
  let := a.normW
  let := a.spaceV
  let := a.spaceW
  have := a.dn
  have := a.ln
  apply M.opNorm_le_bound hk
  intro v
  refine (a.norming (M v) (2*a.D*(a.L*‖v‖)) (by positivity) ?_).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right a.cost (norm_nonneg v))
  intro γ
  have h := holder_action a.dn (mul_nonneg a.ln (norm_nonneg _)) (a.coefficient γ) (a.source γ v)
  constructor
  · intro x hx
    rw [a.rows _ _ _ hx]
    exact h.size _ hx
  intro x hx y hy
  rw [a.rows _ _ _ hx,a.rows _ _ _ hy]
  exact h.diff _ hx _ hy
end Ricci5.Kummer.MovingCap
