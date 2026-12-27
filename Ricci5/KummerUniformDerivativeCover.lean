import Ricci5.KummerMarkedDerivativeCubes
import Ricci5.KummerUniformCoercivity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Selection of physical cubes of uniformly positive normalized radius,
with uniform Hölder bounds on the derivatives of every normalized section.
The chart covering a point can be chosen independently of the section. -/
noncomputable section
open Set Metric Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight
open Schauder

def GradientCoverAt (P : BackgroundScale) (δ α M d C : ℝ) (y : Resolved) : Prop :=
  ∃ (c : LocalPatch) (h : ℝ), d≤h ∧ h≤1 ∧ Admissible P h c ∧
    (∃ x∈closedBall (0:E) (h/4), AtCoordinate P y x c) ∧
    ∀ u : OneForm, SmoothInCharts u → Bounded P δ M u →
      ForcingBound P δ α (physicalForcing P δ u) 1 → GradientBound P δ α u c h C

theorem uniform_normalized_gradient_cover (δ M : ℝ) {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ ε d C : ℝ, 0<ε ∧ 0<d ∧ 0<C ∧ ∀ (P : BackgroundScale), SmallScale P ε →
      ∀ y : Resolved, GradientCoverAt P δ α M d C y := by
  by_contra! fail
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ep (n : ℕ) : 0<e n := by dsimp [e]; positivity
  have elim0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P tiny y bad using (fun n => fail (e n) (e n) ((n:ℝ)+1) (ep n) (ep n) (by positivity))
  have ha : Tendsto (fun n => (P n).a) atTop (𝓝 0) :=
    squeeze_zero (fun n => (P n).ha.le) (fun n => (tiny n).1.le) elim0
  have hS : Tendsto (fun n => (P n).S) atTop (𝓝 0) :=
    squeeze_zero (fun n => (P n).hS.le) (fun n => (tiny n).2.1.le) elim0
  have sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (sq_nonneg _) (P n).hS.le) (fun n => (tiny n).2.2.le) elim0
  obtain ⟨φ,hm,regimes⟩ := classify_sites y hS sep
  have selected : ChartSelection (P ∘ φ) (y ∘ φ) δ α M := by
    rcases regimes with win|cap|shell
    · exact window_chart_selection (ha.comp hm.tendsto_atTop) (hS.comp hm.tendsto_atTop) hα hα' win
    · exact cap_chart_selection (ha.comp hm.tendsto_atTop) (sep.comp hm.tendsto_atTop) hα hα' cap
    · exact shell_chart_selection (ha.comp hm.tendsto_atTop) hα hα' shell
  obtain ⟨c,x,d,dp,d1,xlim,sites,est⟩ := selected
  let h (n : ℕ) := max (e (φ n)) (4*‖x n‖)
  have ht : Tendsto h atTop (𝓝 0) := by
    simpa [h] using (elim0.comp hm.tendsto_atTop).max (xlim.norm.const_mul 4)
  have counter : ∀ᶠ n in atTop, ∃ u : OneForm, SmoothInCharts u ∧ Bounded (P (φ n)) δ M u ∧
      ForcingBound (P (φ n)) δ α (physicalForcing (P (φ n)) δ u) 1 ∧
      ¬ GradientBound (P (φ n)) δ α u (c n) (h n) ((φ n:ℝ)+1) := by
    filter_upwards [sites,ht.eventually_lt_const dp] with n site small
    have neg : ¬ ∀ u : OneForm, SmoothInCharts u → Bounded (P (φ n)) δ M u →
        ForcingBound (P (φ n)) δ α (physicalForcing (P (φ n)) δ u) 1 →
        GradientBound (P (φ n)) δ α u (c n) (h n) ((φ n:ℝ)+1) := by
      intro good
      exact bad (φ n) ⟨c n,h n,le_max_left _ _,small.le.trans d1,site.1.mono small.le,
        ⟨x n,mem_closedBall_zero_iff.mpr (by dsimp [h]; linarith [le_max_right (e (φ n)) (4*‖x n‖)] : ‖x n‖≤h n/4),site.2⟩,good⟩
    push_neg at neg
    exact neg
  obtain ⟨ψ,mono,all⟩ := extraction_of_eventually_atTop counter
  choose u smooth mass rows reject using all
  obtain ⟨t,A,tp,control⟩ := est ψ mono u smooth mass rows
  have grow : Tendsto (fun n => (φ (ψ n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hm.comp mono).tendsto_atTop
  have contradiction : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [control,(ht.comp mono.tendsto_atTop).eventually_lt_const tp,grow.eventually_ge_atTop A]
      with n bounds inc high
    exact reject n (bounds.mono inc.le (by linarith))
  exact contradiction.exists.elim (fun _ hfalse => hfalse)

end Ricci5.Kummer.Concentration
