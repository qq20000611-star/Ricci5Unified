import Ricci5.KummerHorizonExterior

/-! # Compact normalized representatives of points near a collapsing physical axis -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Outside (ρ Above component close)
open Upgrade Cylinder Tracking
open Lens (inspectAll)
variable {d : Bool} {b₀ : Tip} {s : Fits S} {m : E} {Z : Y}

variable {I : Type*} {l : Filter I} {σ δ : I → ℝ} {V : I → Y → Spin}
  {X X' : I → E} {q₀ : I → C2}

omit [FlatShape] in
theorem norm_limit (q : C2) : ‖q‖ ≤ Real.sqrt (flatNorm q) := by
  rw [Prod.norm_def,flatNorm,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  exact max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

theorem sqrt_scale (e : 0 < r) (q : C2) :
    Real.sqrt (flatNorm (r • q)) = r * Real.sqrt (flatNorm q) := by
  rw [Annular.flatNorm_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq e.le]

theorem representative (a : 0 < ρ x) (e : 0 < r) :
    ∃ q : C2, (∃ b, Above x b (r • q)) ∧ Real.sqrt (flatNorm q) ≤ 2 * ρ x / r := by
  obtain ⟨i,w,m,b⟩ := Outside.closest a
  refine ⟨r⁻¹ • w,⟨i,by rw [smul_inv_smul₀ e.ne']; exact m⟩,?_⟩
  rw [sqrt_scale (inv_pos.mpr e),←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right b e.le

theorem axis_limit (p : Ultrafilter I) (X : I → E) (δ : I → ℝ)
    (a : ∀ n, 0 < ρ (X n)) (e : ∀ n, 0 < δ n)
    (h : ∀ᶠ n in p, ρ (X n) ≤ t*δ n) :
    ∃ q₀ : I → C2, ∃ q, Tendsto q₀ p (𝓝 q) ∧ ∀ n, ∃ b, Above (X n) b (δ n • q₀ n) := by
  choose q₀ b m using fun n => representative (a n) (e n)
  have r : ∀ᶠ n in p, q₀ n ∈ Metric.closedBall (0:C2) (2*t) := by
    filter_upwards [h] with n u
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ((norm_limit _).trans (m n)).trans ((div_le_iff₀ (e n)).mpr (by linarith))
  obtain ⟨q,_,k⟩ := ultra_compact (isCompact_closedBall _ _) r
  exact ⟨q₀,q,k,b⟩

end Ricci5.Horizon
