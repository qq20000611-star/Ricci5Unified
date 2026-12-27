import Ricci5.KummerMixedScalar

/-! Differentiate the varying multiple of a constant background
plus a decaying metric error. Only the positive derivatives of the
multiplier need to be small. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Spatial
open Schauder RealGeometry
local notation "∞" => (⊤ : ℕ∞)
variable {S : Set E} {k n : ℕ}

theorem control_constant {α c : ℝ} (hc : ‖c‖ ≤ 1) :
    Control S α k (fun _ => c) 1 := by
  have base {a : ℝ} (ha : ‖a‖ ≤ 1) : Osc S α (fun _ => a) 1 :=
    ⟨zero_le_one,fun _ _ => ha,fun x _ y _ => by
      simp only [sub_self,norm_zero,one_mul]; exact Real.rpow_nonneg dist_nonneg _⟩
  induction k generalizing c with
  | zero => exact base hc
  | succ m ih =>
    refine ⟨base hc,fun _ _ => contDiffAt_const,?_⟩
    intro v _
    unfold dir
    simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
      (ih (c:=0) (by simp))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X} {α : ℝ}

theorem mixed_constant {c : ℝ} (hc : ‖c‖ ≤ 1) :
    Mixed S α k u n (fun _ _ => c) 1 := by
  induction n generalizing c with
  | zero => exact ⟨fun _ _ => Eventually.of_forall (fun _ => contDiffAt_const),control_constant hc⟩
  | succ m ih =>
    refine ⟨fun _ _ => Eventually.of_forall (fun _ => contDiffAt_const),control_constant hc,?_⟩
    intro d _
    unfold pd
    simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
      (ih (c:=0) (by simp))

set_option maxHeartbeats 1400000 in
theorem mixed_rate_product {F : E → X → ℝ} {c : X → ℝ} {G H J a e : ℝ}
    (bound : Mixed S α k u (n+1) F (J*e)) (hc : ContDiffAt ℝ ∞ c u)
    (bc : ∀ i ≤ n+1, ‖iteratedFDeriv ℝ i c u‖ ≤ G)
    (dc : ∀ i ≤ n, ‖iteratedFDeriv ℝ (i+1) c u‖ ≤ H*e)
    {d : X} (hd : ‖d‖ ≤ 1) (ha : ‖a‖ ≤ 1) :
    Mixed S α k u n (fun x p => fderiv ℝ (fun v => c v * (a + F x v)) p d)
      ((2^n*H + 2^(n+1)*(G*J))*e) := by
  obtain ⟨sd,bd⟩ := direction_contraction_jets hd hc
  have const := (mixed_constant (S:=S) (k:=k) (α:=α) (n:=n) (u:=u) ha).scalar sd
    (B:=H*e) (fun i hi => (bd i).trans (dc i hi))
  have err := (bound.scalar hc bc).step hd
  rw [add_mul,mul_assoc (2^n),mul_assoc (2^(n+1)),mul_assoc G]
  rw [mul_one] at const
  apply (const.add err).congr
  intro x hx
  filter_upwards [bound.smooth x hx] with y hy
  filter_upwards [(hy.of_le (m:=1) (by simp)).eventually (by simp),
    (hc.of_le (m:=1) (by simp)).eventually (by simp)] with p hp cp
  have dc' := cp.differentiableAt one_ne_zero
  have df := hp.differentiableAt one_ne_zero
  have eq : (fun v => c v * (a + F y v)) = (fun v => c v * a) + c • F y :=
    funext fun v => mul_add _ _ _
  rw [eq,fderiv_add (dc'.mul_const a) (dc'.smul df)]
  have da := DFunLike.congr_fun (dc'.hasFDerivAt.smul_const a).fderiv d
  exact congrArg (fun t => t + fderiv ℝ (c • F y) p d) da

end Ricci5.Kummer.Spatial
