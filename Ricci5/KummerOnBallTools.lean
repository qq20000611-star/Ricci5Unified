import Ricci5.KummerBackgroundFredholm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Restriction and scalar homogeneity of the full local second-order bound.
A uniform interior estimate on a fixed ball therefore applies to a sequence
of shrinking balls with moving centres, with any divergent upper bound. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder

variable {o p : E} {R s α C D : ℝ}

theorem OnBall.mono {v : E → E} (h : OnBall v o R α C)
    (sub : closedBall p s ⊆ closedBall o R) (le : C ≤ D) : OnBall v p s α D where
  value x hx := (h.value x (sub hx)).trans le
  reg x hx := h.reg x (sub hx)
  grad x hx := (h.grad x (sub hx)).trans le
  second x hx := (h.second x (sub hx)).trans le
  osc x hx y hy := (h.osc x (sub hx) y (sub hy)).trans
    (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg dist_nonneg _))

theorem OnBall.smul {v : E → E} (h : OnBall v o R α C) (t : ℝ) :
    OnBall (fun y => t • v y) o R α (|t| * C) := by
  change OnBall (t • v) o R α _
  have hess : fderiv ℝ (fderiv ℝ (t • v)) = t • fderiv ℝ (fderiv ℝ v) := by
    rw [fderiv_const_smul_field]
    exact fderiv_const_smul_field (𝕜:=ℝ) (f:=fderiv ℝ v) t
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.value x hx) (abs_nonneg t)
  · intro x hx
    exact contDiffAt_const.smul (h.reg x hx)
  · intro x hx
    rw [fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.grad x hx) (abs_nonneg t)
  · intro x hx
    rw [hess,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.second x hx) (abs_nonneg t)
  · intro x hx y hy
    rw [hess,Pi.smul_apply,Pi.smul_apply,mul_assoc]
    have d {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V) :
        dist (t • a) (t • b) = |t| * dist a b := by
      rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,dist_eq_norm]
    exact (d (fderiv ℝ (fderiv ℝ v) x) (fderiv ℝ (fderiv ℝ v) y)).le.trans
      (mul_le_mul_of_nonneg_left (h.osc x hx y hy) (abs_nonneg t))

theorem OnBall.zero (o : E) (R α : ℝ) : OnBall (fun _ => 0) o R α 0 := by
  refine ⟨by simp,fun _ _ => contDiffAt_const,?_,?_,?_⟩ <;> simp

theorem InteriorAt.moving {v : ℕ → E → E} {x : ℕ → E} {e : ℕ → ℝ}
    (h : InteriorAt p α v) (hx : Tendsto x atTop (𝓝 p)) (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ n, 0 < e n) : ∀ᶠ n in atTop, OnBall (v n) (x n) (e n) α (e n)⁻¹ := by
  obtain ⟨r,K,hr,b⟩ := h
  have pos : Tendsto e atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall hp⟩
  have large : Tendsto (fun n => (e n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp pos
  filter_upwards [b,hx.eventually (ball_mem_nhds p (half_pos hr)),
    he.eventually (gt_mem_nhds (half_pos hr)),large.eventually (eventually_ge_atTop K)]
    with n hn hn₁ hn₂ hn₃
  apply hn.mono _ hn₃
  intro y hy
  have d := mem_ball.mp hn₁
  have a := mem_closedBall.mp hy
  have l : e n < r/2 := hn₂
  exact mem_closedBall.mpr ((dist_triangle y (x n) p).trans (by linarith))

end Ricci5.Kummer.Schauder.SecondOrder
