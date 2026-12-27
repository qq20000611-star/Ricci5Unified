import Ricci5.KummerOrbitExceptionalLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

structure DominatedPatch (S : Set C2) (W : ℕ → C2 → Two) (L : C2 → Two) : Prop where
  regular : ∀ n, ∀ x ∈ S, Mode.ClosedTwoAt (W n) x
  limit : ∀ᵐ x ∂windowHaar.restrict S, Tendsto (fun n => W n x) atTop (𝓝 (L x))
  majorant : ∃ b : C2 → ℝ, IntegrableOn b S windowHaar ∧
    ∀ᵐ x ∂windowHaar.restrict S, ∀ n, ‖W n x‖^2 ≤ b x

theorem dominated_of_gap {S : Set C2} (hk : IsCompact S)
    {W : ℕ → C2 → Two} (reg : ∀ n, ∀ x ∈ S, Mode.ClosedTwoAt (W n) x)
    {B : ℝ} (bd : ∀ n : ℕ, (∫ x in S, ‖W (n+1) x - W n x‖^2 ∂windowHaar) ≤ (1/64)^n * B) :
    DominatedPatch S W (fun x => limUnder atTop (fun n => W n x)) := by
  have c (n) : ContinuousOn (W n) S :=
    fun x hx => (reg n x hx).1.continuousAt.continuousWithinAt
  have hi (n) : Integrable (fun x => ‖W (n+1) x - W n x‖^2) (windowHaar.restrict S) :=
    (((c (n+1)).sub (c n)).norm.pow 2).integrableOn_compact hk
  obtain ⟨b,ib,ab⟩ := energy_majorant (fun n x => sq_nonneg _) hi bd
  have a : ∀ᵐ x ∂windowHaar.restrict S,
      Tendsto (fun n => W n x) atTop (𝓝 (limUnder atTop (fun n => W n x))) ∧
      ∀ n, ‖W n x‖^2 ≤ 2*‖W 0 x‖^2 + 32*b x := by
    filter_upwards [ab] with x hx
    let f (n) := W n x
    let C := 2 * Real.sqrt (b x)
    have bp : 0 ≤ b x := (mul_nonneg (by norm_num) (sq_nonneg _)).trans (hx 0)
    have cp : 0 ≤ C := by unfold C;positivity
    have d (n : ℕ) : dist (f n) (f (n+1)) ≤ C / 2 / 2^n := by
      rw [dist_comm,dist_eq_norm,le_div_iff₀ (by positivity),show C/2 = Real.sqrt (b x) by
        unfold C;ring]
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow,←pow_mul,mul_comm n,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_comm]
      exact hx n
    have cv := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two d)
    obtain ⟨z,hz⟩ := cv
    refine ⟨tendsto_nhds_limUnder ⟨z,hz⟩,?_⟩
    intro n
    have un : ‖f n‖ ≤ ‖f 0‖ + 2*C := by
      have e := dist_le_of_le_geometric_two_of_tendsto d hz n
      have le := div_le_self cp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n))
      have t := dist_le_of_le_geometric_two_of_tendsto₀ d hz
      have dt := dist_triangle_right (f n) (f 0) z
      rw [dist_eq_norm (f n) (f 0)] at dt
      linarith only [(abs_le.mp (abs_norm_sub_norm_le (f n) (f 0))).2,dt,e,t,le]
    apply (pow_le_pow_left₀ (norm_nonneg _) un 2).trans
    change (‖f 0‖ + 2*C)^2 ≤ 2*‖f 0‖^2 + 32*b x
    have ce : C ^ 2 = 4*b x := by unfold C;rw [mul_pow,Real.sq_sqrt bp];ring
    nlinarith only [ce,sq_nonneg (‖f 0‖ - 2*C)]
  have i0 : IntegrableOn (fun x => ‖W 0 x‖^2) S windowHaar :=
    ((c 0).norm.pow 2).integrableOn_compact hk
  exact ⟨reg,a.mono (fun _ hx => hx.1),_,(i0.const_mul 2).add (ib.const_mul 32),
    a.mono (fun _ hx => hx.2)⟩

theorem DominatedPatch.mem {S : Set C2} (hk : IsCompact S)
    {W : ℕ → C2 → Two} {L : C2 → Two} (h : DominatedPatch S W L) :
    MemLp L 2 (windowHaar.restrict S) := by
  have c (n) : ContinuousOn (W n) S :=
    fun x hx => (h.regular n x hx).1.continuousAt.continuousWithinAt
  have m := aestronglyMeasurable_of_tendsto_ae _
    (fun n => (c n).aestronglyMeasurable hk.measurableSet) h.limit
  obtain ⟨b,ib,bd⟩ := h.majorant
  apply (memLp_two_iff_integrable_sq_norm m).mpr
  apply Integrable.mono' ib (m.norm.pow 2)
  filter_upwards [h.limit,bd] with x hx bx
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  exact le_of_tendsto (hx.norm.pow 2) (Eventually.of_forall bx)

end Ricci5.Kummer.Forms.IndependentMarking
