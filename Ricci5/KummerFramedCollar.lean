import Ricci5.KummerFramingEstimates
import Ricci5.KummerRadialFraming

/-! Uniform mixed derivatives on the rescaled framing collar. The cap scale,
three period coordinates, and four real link coordinates may all vary. -/
noncomputable section
open Set
open scoped Quaternion
namespace Ricci5.Kummer.PeriodFrame

theorem turn_scale (q x : ℍ) (a : ℝ) {r : ℝ} (hr : 0<r) :
    turn (r*a) q (r • x)=r • turn a q x := by
  have h : transition (r*a) (r • x)=transition a x := by
    simp only [transition,Quaternion.normSq_smul,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
  rw [turn,h,turn,Algebra.mul_smul_comm]

abbrev CollarCoordinates := ℝ × Period × ℍ

private def conjugateLinear : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' := Quaternion.star_smul

private def chosen (back : Bool) (p : Period) := if back then star (lift p) else lift p

def collar (back : Bool) (v : CollarCoordinates) := turn v.1 (chosen back v.2.1) v.2.2

/-- Relative coordinates use α=a/a₀, p=Ξ/r₀ and x=x_phys/a₀. -/
def rescaledCollar (back : Bool) (a₀ r₀ : ℝ) (v : CollarCoordinates) :=
  a₀⁻¹ • turn (a₀*v.1) (chosen back (r₀ • v.2.1)) (a₀ • v.2.2)

theorem rescaledCollar_eq (back : Bool) {a₀ r₀ : ℝ} (ha : 0<a₀) (hr : 0<r₀) :
    rescaledCollar back a₀ r₀=collar back := by
  funext v
  simp [rescaledCollar,collar,chosen,lift_scale _ hr,turn_scale _ _ _ ha,smul_smul,ha.ne']

private theorem collar_smoothAt {v : CollarCoordinates} (ha : 0<v.1) (hh : 0<horizontal v.2.1)
    (hband : |v.2.1 2| ≤ magnitude v.2.1/2) (back : Bool) :
    ContDiffAt ℝ (⊤ : ℕ∞) (collar back) v := by
  have hm : 0<magnitude v.2.1 := Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  have hr := lift_re_lower hh (show |v.2.1 2/magnitude v.2.1|≤1/2 by
    rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]; linarith)
  have hq := (lift_smoothAt hh).comp v (contDiffAt_fst.comp v contDiffAt_snd)
  have hx : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : CollarCoordinates => u.2.2) v :=
    contDiffAt_snd.comp v contDiffAt_snd
  cases back with
  | false => exact turn_smoothAt contDiffAt_fst ha hq hx (lift_unit hh) hr
  | true =>
    have hc := conjugateLinear.toContinuousLinearMap.contDiff.contDiffAt.comp v hq
    exact turn_smoothAt contDiffAt_fst ha hc hx ((Quaternion.normSq_star _).trans (lift_unit hh))
      (by simpa [chosen] using hr)

/-- A single constant controls every component of the derivative of order n,
also when the physical cap radius and the magnitude of its periods tend to zero. -/
theorem uniform_collar_derivatives (back : Bool) (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ a₀ r₀ : ℝ, 0<a₀ → 0<r₀ → ∀ v : CollarCoordinates,
      v.1∈Icc (1/2:ℝ) 2 → (∀ i, |v.2.1 i|≤2) → 1/2≤horizontal v.2.1 →
      |v.2.1 2|≤magnitude v.2.1/2 → ‖v.2.2‖≤M →
      ‖iteratedFDeriv ℝ n (rescaledCollar back a₀ r₀) v‖ ≤ C := by
  let K : Set Period := (Icc (fun _ => (-2:ℝ)) (fun _ => (2:ℝ)) ∩ {p | 1/2≤horizontal p}) ∩
    {p | |p 2|≤magnitude p/2}
  have hhor : Continuous horizontal := Real.continuous_sqrt.comp
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
  have hmag : Continuous magnitude := Real.continuous_sqrt.comp ((hhor.pow 2).add ((continuous_apply 2).pow 2))
  have hk : IsCompact K := (isCompact_Icc.inter_right (isClosed_le continuous_const hhor)).inter_right
    (isClosed_le (continuous_apply 2).abs (hmag.div_const 2))
  let D : Set CollarCoordinates := Icc (1/2:ℝ) 2 ×ˢ K ×ˢ Metric.closedBall (0:ℍ) M
  have hd : IsCompact D := isCompact_Icc.prod (hk.prod (isCompact_closedBall _ _))
  have hcont : ContinuousOn (fun v => ‖iteratedFDeriv ℝ n (collar back) v‖) D := by
    intro v hv
    have h := collar_smoothAt (v:=v) (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv.1.1)
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv.2.1.1.2) hv.2.1.2 back
    have hn : (n:WithTop ℕ∞)<(↑(⊤:ℕ∞):WithTop ℕ∞) := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)
    exact (h.differentiableAt_iteratedFDeriv hn).continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := hd.bddAbove_image hcont
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro a₀ r₀ ha hr v hv hc hh hb hx
  have hD : v∈D := ⟨hv,⟨⟨⟨fun i => (abs_le.mp (hc i)).1,fun i => (abs_le.mp (hc i)).2⟩,hh⟩,hb⟩,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hx⟩
  rw [rescaledCollar_eq back ha hr]
  exact (hC (mem_image_of_mem _ hD)).trans (le_max_left _ _)

end Ricci5.Kummer.PeriodFrame
