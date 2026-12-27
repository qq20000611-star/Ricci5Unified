import Ricci5.KummerMixedProduct
import Ricci5.KummerShiftRecursion

/-! Multiplication by parameter-dependent scalars and composition
with the scalar length at a tip. Neither operation changes the weight. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Spatial
open Schauder RealGeometry
local notation "∞" => (⊤ : ℕ∞)
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set E} {α A B : ℝ} {u : X} {f : E → X → Y} {k n : ℕ}

theorem Control.scalar {g : E → Y} {c : ℝ} (h : Control S α k g A)
    (hc : ‖c‖ ≤ B) : Control S α k (c • g) (B*A) := by
  have nn := (norm_nonneg c).trans hc
  have base {v : E → Y} (b : Osc S α v A) : Osc S α (c • v) (B*A) := by
    refine ⟨mul_nonneg nn b.nn,?_,?_⟩
    · intro x hx
      rw [Pi.smul_apply,norm_smul]
      exact mul_le_mul hc (b.val x hx) (norm_nonneg _) nn
    · intro x hx y hy
      rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_assoc]
      exact mul_le_mul hc (b.osc x hx y hy) (norm_nonneg _) nn
  induction k generalizing g with
  | zero => exact base h.base
  | succ m ih =>
    refine ⟨base h.base,fun x hx => contDiffAt_const.smul (h.diff x hx),?_⟩
    intro v hv
    have eq : dir v (c • g) = c • dir v g := by
      funext x
      unfold dir
      rw [fderiv_const_smul_field]
      rfl
    rw [eq]
    exact ih (h.step hv)

theorem Mixed.scalar {c : X → ℝ} (h : Mixed S α k u n f A) (sm : ContDiffAt ℝ ∞ c u)
    (b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ B) :
    Mixed S α k u n (fun x p => c p • f x p) (2^n*(B*A)) := by
  induction n generalizing f c with
  | zero =>
    rw [pow_zero,one_mul]
    refine ⟨?_,h.base.scalar (c:=c u) (by simpa only [norm_iteratedFDeriv_zero] using b 0 le_rfl)⟩
    intro x hx
    filter_upwards [h.smooth x hx] with y hy
    exact sm.smul hy
  | succ m ih =>
    have bc : ‖c u‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using b 0 (by omega)
    have bn := (norm_nonneg _).trans bc
    have an := h.base.base.nn
    refine ⟨?_,(h.base.scalar bc).mono (Subset.refl _)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))),?_⟩
    · intro x hx
      filter_upwards [h.smooth x hx] with y hy
      exact sm.smul hy
    intro d hd
    obtain ⟨sd,bd⟩ := direction_contraction_jets hd sm
    have left := ih (h.step hd) sm (fun i hi => b i (by omega))
    have right := ih h.drop sd (fun i hi => (bd i).trans (b (i+1) (by omega)))
    apply ((left.add right).mono (Subset.refl _)
      (show _ ≤ 2^(m+1)*(B*A) from le_of_eq (by ring))).congr
    intro x hx
    filter_upwards [h.smooth x hx] with y hy
    filter_upwards [(hy.of_le (m:=1) (by simp)).eventually (by simp),
      (sm.of_le (m:=1) (by simp)).eventually (by simp)] with p hp cp
    exact DFunLike.congr_fun (((cp.differentiableAt one_ne_zero).hasFDerivAt.smul
      (hp.differentiableAt one_ne_zero).hasFDerivAt).fderiv) d

def compCost (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => 1 + 2^i * (B * compCost B i)

theorem compCost_pos (hb : 0 ≤ B) (n : ℕ) : 0 < compCost B n := by
  induction n with
  | zero => exact one_pos
  | succ i ih => rw [compCost]; positivity

set_option maxHeartbeats 1000000 in
theorem mixed_comp {F : E → ℝ → Y} {c : X → ℝ} (hc : ContDiffAt ℝ ∞ c u)
    (b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ B)
    (sm : ParamSmooth S (c u) F)
    (bounds : ∀ i ≤ n, Control S α k (fun x => iteratedDeriv i (F x) (c u)) A) :
    Mixed S α k u n (fun x p => F x (c p)) (compCost B n * A) := by
  induction n generalizing F with
  | zero =>
    rw [compCost,one_mul]
    refine ⟨?_,by simpa only [iteratedDeriv_zero] using bounds 0 le_rfl⟩
    intro x hx
    filter_upwards [sm x hx] with y hy
    exact hy.comp u hc
  | succ m ih =>
    have base : Control S α k (fun x => F x (c u)) A := by
      simpa only [iteratedDeriv_zero] using bounds 0 (by omega)
    have bn := (norm_nonneg _).trans (b 0 (by omega))
    have an := base.base.nn
    have cp := compCost_pos bn m
    rw [compCost,add_mul,one_mul]
    refine ⟨?_,base.mono (Subset.refl _) (le_add_of_nonneg_right (by positivity)),?_⟩
    · intro x hx
      filter_upwards [sm x hx] with y hy
      exact hy.comp u hc
    intro d hd
    obtain ⟨sd,bd⟩ := direction_contraction_jets hd hc
    have dsm : ParamSmooth S (c u) (fun x => deriv (F x)) := by
      intro x hx
      filter_upwards [sm x hx] with y hy
      exact (hy.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
    have derivs := ih (fun i hi => b i (by omega)) dsm (fun i hi => by
      simpa only [iteratedDeriv_succ'] using bounds (i+1) (by omega))
    have prod := derivs.scalar sd (B:=B) (fun i hi => (bd i).trans (b (i+1) (by omega)))
    rw [← mul_assoc B,← mul_assoc] at prod
    apply (prod.mono (Subset.refl _) (le_add_of_nonneg_left an)).congr
    intro x hx
    filter_upwards [sm x hx] with y hy
    filter_upwards [(hc.of_le (m:=1) (by simp)).eventually (by simp),
      hc.continuousAt.eventually ((hy.of_le (m:=1) (by simp)).eventually (by simp))] with p hp yp
    have e := ((yp.differentiableAt one_ne_zero).hasFDerivAt.comp p
      (hp.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    change fderiv ℝ (F y ∘ c) p d = _
    rw [e,ContinuousLinearMap.comp_apply]
    change _ = fderiv ℝ c p d • (fderiv ℝ (F y) (c p) 1)
    rw [← map_smul,smul_eq_mul,mul_one]

end Ricci5.Kummer.Spatial
