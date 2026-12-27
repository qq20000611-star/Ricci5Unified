import Ricci5.KummerPeriodPhysical

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The physical covector depends on the full vector of marked periods.
Evaluating its parameter derivatives on arbitrary unit directions retains
the weighted spatial C² and Hölder bounds, with the same chart scale. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder GaugeWeight

theorem frechet_unweighted_iterated {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ : ℝ} {U : Set (Tip → ℝ)} {w : (Tip → ℝ) → WeightedC2 P p ν α δ}
    (valid : ∀ y, (p y).valid P y δ) (hu : IsOpen U)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) (n : ℕ) {u : Tip → ℝ} (hit : u ∈ U)
    (d : Fin n → (Tip → ℝ)) (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ) :
    iteratedFDeriv ℝ n (fun b => (p y).unweighted P (WeightedC2.toForm (w b)) x) u d =
      (p y).unweighted P (WeightedC2.toForm (iteratedFDeriv ℝ n w u d)) x := by
  let L := (p y).scale P • chartGaugeCLM P (p:=p) ν α y hx
  have e (v : WeightedC2 P p ν α δ) :
      (p y).unweighted P (WeightedC2.toForm v) x = L v := by
    change _ = (p y).scale P • chartGauge v y x
    rw [chartGauge_unweight v (valid y), Pi.smul_apply, smul_smul,
      mul_inv_cancel₀ (valid y).scale_pos.ne', one_smul]
  simp_rw [e]
  change iteratedFDeriv ℝ n (L ∘ w) u d = _
  rw [L.iteratedFDeriv_comp_left (hw.contDiffAt (hu.mem_nhds hit)) (by simp)]
  rfl

theorem frechet_physical_bound {ν α δ : ℝ} (lo : 0 < ν) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {U : Set (Tip → ℝ)} {w : (Tip → ℝ) → WeightedC2 P p ν α δ},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) → IsOpen U → ContDiffOn ℝ (⊤ : ℕ∞) w U →
      ∀ (n : ℕ) {u : Tip → ℝ} {B : ℝ}, u ∈ U → ‖iteratedFDeriv ℝ n w u‖ ≤ B * P.a^(ν+1) →
      ∀ d : Fin n → (Tip → ℝ), (∀ i, ‖d i‖ ≤ 1) → ∀ y s, s < δ →
        OnBall (fun x => iteratedFDeriv ℝ n
          (fun t => (p y).unweighted P (WeightedC2.toForm (w t)) x) u d)
          (p y).center s α (K * B * P.a^(ν+1) / (radiusAt P.a y)^ν) := by
  obtain ⟨K,hk,up⟩ := SchauderPatch.uniform_scale hd
  refine ⟨K^ν, Real.rpow_pos_of_pos hk _,?_⟩
  intro P p U w ha valid hu hw n u B hit bound d unit y s hs
  have eval : ‖iteratedFDeriv ℝ n w u d‖ ≤ B * P.a^(ν+1) := by
    refine ((iteratedFDeriv ℝ n w u).le_opNorm d).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans bound)
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => unit i)
  have h := (iteratedFDeriv ℝ n w u d).norm_le_iff.mp eval
  rw [mul_assoc (K^ν)]
  apply (SchauderPatch.unweight (h.localBound y s hs) h.nonneg lo
    (P.ha.trans_le (radius_lower P.ha y)) hk (valid y).scale_pos (up P ha y _ (valid y))).of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hs hx)] with z hz
  exact frechet_unweighted_iterated valid hu hw n hit d y hz

end Ricci5.Kummer.RealGeometry
