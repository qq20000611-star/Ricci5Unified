import Ricci5.KummerTransversePaid

/-! # Absolute integrability of the finite coefficient tests, including arbitrary signed fluxes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

open ALE (rad amp Spin)
variable {H : ι → Y → Bool → C2 → Form C2} {B : Field}
  {A : Bool → C2 → Form C2} {Q : Space4 → Mat4}

variable {J : Kernel}
open EguchiHanson.AngularForms

theorem kernel_bound (J : Kernel) (p : 0 < b) : ∃ M > (0:ℝ), ∀ i j w, w ∈ Icc 0 1 →
    |J.eval i j (w,b)| ≤ M := by
  have r (u : Fin 4 × Fin 4) : ContinuousOn (fun w => J.eval u.1 u.2 (w,b)) (Icc 0 1) :=
    fun w _ => ((J.smooth _ _ (w,b) p).continuousAt.comp
      (f:=fun w => (w,b)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  choose M h using fun u => isCompact_Icc.exists_bound_of_continuousOn (r u)
  obtain ⟨N,m⟩ := (Set.finite_range M).bddAbove
  exact ⟨max 1 N,by positivity,fun i j w e => (Real.norm_eq_abs _).symm.trans_le
    ((h (i,j) _ e).trans ((m (mem_range_self _)).trans (le_max_right _ _)))⟩

theorem integrable (k : VolumeRead.Paid b Q M) (s : Real.sqrt b ≤ 1/144) (J : Kernel) :
    Integrable (J.test b Q) VolumeRead.fixed := by
  obtain ⟨N,n,h⟩ := kernel_bound J k.pos
  have p := k.pos
  have c := k.cost
  have a := Real.sqrt_pos.mpr p
  let D := N*(M/Real.sqrt b)
  have m : 0 ≤ D := by unfold D; positivity
  refine (weight_int.const_mul (16*D)).mono' (J.measurable p k.regular) ?_
  filter_upwards [VolumeRead.ae_chart] with y e
  have l : 0 < y.1 := e.1.1
  by_cases v : rad b y.1 ≤ 4*opening b
  · have r := ALE.rad_gt a l
    rw [Real.sq_sqrt p.le] at r
    have g : y.1 ≤ 1 := le_of_not_gt fun u => v.not_gt (restricted s u)
    have z (i j : Fin 4) : |J.eval i j (y.1,b) * CapTest.adapt b Q (coords y) i j| ≤ D := by
      rw [abs_mul]
      have u := (k.bound _ e v i j).trans
        (div_le_div_of_nonneg_left c a r.le)
      exact mul_le_mul (h _ _ _ ⟨l.le,g⟩) u (abs_nonneg _) n.le
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (weight_ge _ (band_mem e g)))
    rw [Real.norm_eq_abs,Kernel.test]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => z i j)) ?_
    simp
    linarith
  rw [Kernel.test]
  simp only [J.off _ _ (y.1,b) p (lt_of_not_ge v),zero_mul,Finset.sum_const_zero,norm_zero]
  exact mul_nonneg (by positivity) (weight_nn _)

end Ricci5.Transverse
