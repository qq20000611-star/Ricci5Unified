import Ricci5.KummerVariableInterior
import Mathlib.Analysis.Calculus.Deriv.MeanValue

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A coordinate difference quotient on a segment inside the outer box
controls the first derivative with an arbitrarily small multiple of its
scaled Hölder seminorm. The segment length is relative to the box. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv

theorem step_norm (i : I) (r : ℝ) :
    ‖r • (Pi.single i (1:ℝ) : E)‖ = |r| := by
  rw [norm_smul,Real.norm_eq_abs,Pi.norm_single,norm_one,mul_one]

theorem derivative_sample {p : E} {f : E → ℝ} {r U : ℝ}
    (hr : 0<r) (hd : ∀ q∈closedBall p r, DifferentiableAt ℝ f q)
    (hv : ∀ q∈closedBall p r, |f q|≤U) (i : I) :
    ∃ q∈closedBall p r, r * |D f i q| ≤ 2*U := by
  let v : E := Pi.single i 1
  let g (s : ℝ) := p + s • v
  have mem {s : ℝ} (hs : s∈Icc 0 r) : g s ∈ closedBall p r := by
    rw [mem_closedBall,dist_eq_norm,show g s-p=s • v by simp [g],step_norm,abs_of_nonneg hs.1]
    exact hs.2
  have diff (s : ℝ) (hs : s∈Icc 0 r) : HasDerivAt (fun x => f (g x)) (D f i (g s)) s := by
    have dg : HasDerivAt g v s := by
      simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const v).const_add p
    exact (hd _ (mem hs)).hasFDerivAt.comp_hasDerivAt s dg
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (fun x => f (g x)) (fun x => D f i (g x))
    hr (fun s hs => (diff s hs).continuousAt.continuousWithinAt)
    (fun s hs => diff s (Ioo_subset_Icc_self hs))
  refine ⟨g s,mem (Ioo_subset_Icc_self hs),?_⟩
  rw [h,sub_zero,abs_div,abs_of_pos hr,mul_div_cancel₀ _ hr.ne']
  exact (abs_sub _ _).trans ((add_le_add (hv _ (mem (right_mem_Icc.mpr hr.le)))
    (hv _ (mem (left_mem_Icc.mpr hr.le)))).trans_eq (two_mul _).symm)

theorem interpolate {p : E} {f : E → ℝ} {t δ α U A : ℝ}
    (ht : 0<t) (hδ : 0<δ) (ha : 0<α) (hA : 0≤A)
    (hd : ∀ q∈closedBall p (δ*t), DifferentiableAt ℝ f q)
    (hv : ∀ q∈closedBall p (δ*t), |f q|≤U) (i : I)
    (osc : ∀ q∈closedBall p (δ*t), t^(1+α)*|D f i q-D f i p|≤A*‖q-p‖^α) :
    t * |D f i p| ≤ 2*U/δ + A * δ^α := by
  obtain ⟨q,hq,amp⟩ := derivative_sample (mul_pos hδ ht) hd hv i
  have d : ‖q-p‖ ≤ δ*t := by simpa [mem_closedBall,dist_eq_norm] using! hq
  have osc' := (osc q hq).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) d ha.le) hA)
  rw [Real.rpow_add ht,Real.rpow_one,Real.mul_rpow hδ.le ht.le] at osc'
  have a : t * |D f i q| ≤ 2*U/δ := by rw [le_div_iff₀ hδ]; linarith
  have b : t * |D f i q-D f i p| ≤ A * δ^α := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht α)
    linarith
  have e : |D f i p| ≤ |D f i q| + |D f i q-D f i p| := by
    simpa only [sub_sub_cancel] using! abs_sub (D f i q) (D f i q-D f i p)
  linarith [mul_le_mul_of_nonneg_left e ht.le]

end SecondOrder
end Ricci5.Kummer.Schauder
