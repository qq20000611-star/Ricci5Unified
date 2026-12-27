import Ricci5.KummerCollarActive

/-! # Descent of the vertical tensor and its connection across every active overlap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

structure Across (S : ℝ) (v : Spin) (i j : ChartIndex) (p q : C2) (L : C2 →L[ℂ] C2) : Prop where
  leaf : ∀ x y, vertical S v j q (L x) (L y) = vertical S v i p x y
  drift : ∀ w, horizontalMap S v j q w = L (horizontalMap S v i p w)

theorem slope (b : Tip) {y : Resolved} (s t : Bool) (h : s ≠ t)
    (m : y ∈ chartSet b s) (n : y ∈ chartSet b t) : (coordinates b s y).1 ≠ 0 := by
  cases s <;> cases t
  · exact (h rfl).elim
  · exact overlap_slope_ne_zero b m n
  · rw [chart_transition b y n m]
    exact inv_ne_zero (overlap_slope_ne_zero b n m)
  · exact (h rfl).elim

theorem patch (S : ℝ) (h : Band v) (b c : Tip) (s t : Bool)
    [Nonempty (ChartIndex.cap b s).domain] [Nonempty (ChartIndex.cap c t).domain]
    (p q : affineDomain) (e : chartParam b s p = chartParam c t q) :
    Across S v (.cap b s) (.cap c t) p q
      (fderiv ℂ ((ChartIndex.cap c t).chart ∘ (ChartIndex.cap b s).chart.symm) p.val) := by
  let i := ChartIndex.cap b s
  let j := ChartIndex.cap c t
  have same : i.param p = j.param q := e
  have m : p.val ∈ i.chart.target := i.chart_target.symm ▸ p.property
  have n : i.chart.symm p.val ∈ j.chart.source := by
    rw [i.chart_symm_param p,same]; exact j.param_mem_source q
  obtain ⟨l,_,d⟩ := cap_chart_formula b c s t m n
  have a : capChange s t p.val = q.val := d.self_of_nhds.symm.trans (by
    change (j.chart ∘ i.chart.symm) p.val = _
    rw [Function.comp_apply,i.chart_symm_param p,same]; exact j.chart_param q)
  have k : s ≠ t → p.val.1 ≠ 0 := by
    intro u
    have w : chartParam b s p ∈ chartSet b t := by rw [e,l]; exact param_mem _ _ _
    have z := slope b s t u (param_mem b s p) w
    rwa [coordinates_param] at z
  have r := cap_change S h s t k
  rw [a] at r
  rw [d.fderiv_eq]
  exact ⟨r.1,r.2⟩

end Ricci5.Collar
