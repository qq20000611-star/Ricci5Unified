import Ricci5.KummerLocalGaugeJet
import Ricci5.KummerTargetLimit
import Ricci5.KummerChartGaugeBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Parameter derivatives of the physical, unweighted covector in
each chart, including the spatial second derivatives and their
Hölder oscillation. The period variation is additive on all caps. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

theorem unweighted_iterated {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ : ℝ} {U : Set ℝ} {w : ℝ → WeightedC2 P p ν α δ}
    (valid : ∀ y, (p y).valid P y δ)
    (hu : IsOpen U) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) (n : ℕ) {u : ℝ} (hit : u ∈ U)
    (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ) :
    iteratedDeriv n (fun b => (p y).unweighted P (WeightedC2.toForm (w b)) x) u =
      (p y).unweighted P (WeightedC2.toForm (iteratedDeriv n w u)) x := by
  let L := (p y).scale P • chartGaugeCLM P (p:=p) ν α y hx
  have e (v : WeightedC2 P p ν α δ) :
      (p y).unweighted P (WeightedC2.toForm v) x = L v := by
    change _ = (p y).scale P • chartGauge v y x
    rw [chartGauge_unweight v (valid y),Pi.smul_apply,smul_smul,
      mul_inv_cancel₀ (valid y).scale_pos.ne',one_smul]
  simp_rw [e]
  change iteratedDeriv n (L ∘ w) u = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left (hw.contDiffAt
    (hu.mem_nhds hit)) (by simp),iteratedDeriv_eq_iteratedFDeriv]
  rfl

theorem iterated_physical_bound {ν α δ : ℝ} (lo : 0 < ν) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {U : Set ℝ} {w : ℝ → WeightedC2 P p ν α δ},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) → IsOpen U → ContDiffOn ℝ (⊤ : ℕ∞) w U →
      ∀ (n : ℕ) {u B : ℝ}, u ∈ U → ‖iteratedDeriv n w u‖ ≤ B * P.a^(ν+1) →
      ∀ y s, s < δ →
        OnBall (fun x => iteratedDeriv n
          (fun t => (p y).unweighted P (WeightedC2.toForm (w t)) x) u)
          (p y).center s α (K * B * P.a^(ν+1) / (radiusAt P.a y)^ν) := by
  obtain ⟨K,hk,up⟩ := SchauderPatch.uniform_scale hd
  refine ⟨K^ν, Real.rpow_pos_of_pos hk _,?_⟩
  intro P p U w ha valid hu hw n u B hit bound y s hs
  have h := (iteratedDeriv n w u).norm_le_iff.mp bound
  rw [mul_assoc (K^ν)]
  apply (SchauderPatch.unweight (h.localBound y s hs) h.nonneg lo
    (P.ha.trans_le (radius_lower P.ha y)) hk (valid y).scale_pos (up P ha y _ (valid y))).of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hs hx)] with z hz
  exact unweighted_iterated valid hu hw n hit y hz

end Ricci5.Kummer.RealGeometry
