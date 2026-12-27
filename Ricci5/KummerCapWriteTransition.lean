import Ricci5.KummerCapWriteParameters

/-! # Compatibility across every cap overlap for independently prescribed amplitudes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open Kummer.Forms Kummer.AxisHeat
variable {U V : Tip → Spin}

def localPart (v : Spin) (U : Tip → Spin) : ChartIndex → C2 → Form C2
  | .cap b d => put v (U b) d
  | .window _ => fun _ => 0

theorem symm (v : Spin) (U : Tip → Spin) (i : ChartIndex) (p : C2) :
    Mark.Symm (localPart v U i p) := by
  cases i
  · intro i j; rfl
  · exact symmetric _ _ _ _

theorem through (h : Mark.Band v) (d i : Bool) (k : d ≠ i → p.1 ≠ 0) (u : Spin) :
    ∀ x y, put v u i (capChange d i p) (fderiv ℂ (capChange d i) p x)
      (fderiv ℂ (capChange d i) p y) = put v u d p x y := by
  by_cases m : d = i
  · subst i
    have l : capChange d d = id := by funext y; simp [capChange]
    simp [l]
  have l : capChange d i = affineChange := by funext y; simp [capChange,m]
  have e : i = !d := by cases d <;> cases i <;> simp_all
  rw [l,e]
  exact compatible h.scale_pos _ p (k m) d

def Across (v : Spin) (U : Tip → Spin) (i j : ChartIndex) (p q : C2) (L : C2 →L[ℂ] C2) :=
  ∀ x y, localPart v U j q (L x) (L y) = localPart v U i p x y

theorem patch (U : Tip → Spin) (h : Mark.Band v) (b c : Tip) (s t : Bool)
    [Nonempty (ChartIndex.cap b s).domain] [Nonempty (ChartIndex.cap c t).domain]
    (p q : affineDomain) (e : chartParam b s p = chartParam c t q) :
    Across v U (.cap b s) (.cap c t) p q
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
    have z := Collar.slope b s t u (param_mem b s p) w
    rwa [coordinates_param] at z
  have r := through h s t k (U b)
  rw [a] at r
  rw [d.fderiv_eq]
  subst c
  exact r

end Ricci5.CapWrite
