import Ricci5.KummerForcingCompactness
import Ricci5.KummerPhysicalRowScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Quantitative coercivity for the static one-form problem on the
degenerating Kummer resolution. All constants precede the choice of
background, smooth form and forcing. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ENNReal
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Schauder

def SmallScale (P : BackgroundScale) (ε : ℝ) : Prop :=
  P.a<ε ∧ P.S<ε ∧ P.a^2/P.S<ε

theorem physical_bound_smul {P : BackgroundScale} {δ α B : ℝ} {u : OneForm}
    (H : ForcingBound P δ α (physicalForcing P δ u) B) {t : ℝ} (ht : 0≤t) :
    ForcingBound P δ α (physicalForcing P δ (t • u)) (t*B) := by
  intro c h hh h1 ok k
  obtain ⟨v,d⟩ := H c h hh h1 ok k
  constructor
  · intro x hx
    change |c.rows P δ (t • u) k x|≤_
    rw [physical_rows_smul,abs_mul,abs_of_nonneg ht,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (v x hx) ht
  · intro x hx y hy
    change |c.rows P δ (t • u) k x-c.rows P δ (t • u) k y|≤_
    rw [physical_rows_smul,physical_rows_smul,←mul_sub,abs_mul,abs_of_nonneg ht,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (d x hx y hy) ht

/-- A normalized field has a uniformly positive physical residual on
some admissible chart test. -/
theorem uniform_forcing_gap {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (P : BackgroundScale), SmallScale P ε → ∀ (u : OneForm),
      SmoothInCharts u → Bounded P δ 1 u → (∃ y, mass P δ u y=1) →
      ¬ ForcingBound P δ α (physicalForcing P δ u) ε := by
  by_contra! bad
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<e n := by dsimp [e]; positivity
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P scale u smooth upper mark bound using (fun n => bad (e n) (pos n))
  have ha : Tendsto (fun n => (P n).a) atTop (𝓝 0) :=
    squeeze_zero (fun n => (P n).ha.le) (fun n => (scale n).1.le) lim
  have hS : Tendsto (fun n => (P n).S) atTop (𝓝 0) :=
    squeeze_zero (fun n => (P n).hS.le) (fun n => (scale n).2.1.le) lim
  have sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (sq_nonneg _) (P n).hS.le) (fun n => (scale n).2.2.le) lim
  obtain ⟨cap,capZero,win,winZero,shell⟩ := forcing_controls ha hS sep smooth bound lim
  choose y hy using mark
  exact no_unit_concentration ha hS sep upper hδ hδ' hα hα' cap capZero win winZero shell ⟨y,hy⟩

theorem uniform_weighted_apriori {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ (P : BackgroundScale), SmallScale P ε → ∀ (u : OneForm) (B : ℝ),
      SmoothInCharts u → 0≤B → ForcingBound P δ α (physicalForcing P δ u) B →
      ∀ y : Resolved, Real.sqrt (mass P δ u y)≤C*B := by
  obtain ⟨ε,hε,gap⟩ := uniform_forcing_gap hδ hδ' hα hα'
  refine ⟨ε,ε⁻¹,hε,inv_pos.mpr hε,?_⟩
  intro P small u B hu hB data y
  by_cases zero : u=0
  · have v := (bounded_zero_iff P δ u).mpr zero y
    rw [Real.sqrt_eq_zero_of_nonpos v]
    exact mul_nonneg (inv_nonneg.mpr hε.le) hB
  obtain ⟨t,p,ht,upper,unit⟩ := normalize_maximum P δ hu.continuous zero
  have lb : ε≤t*B := by
    by_contra! lt
    exact gap P small (t • u) (hu.smul t) upper ⟨p,unit⟩ ((physical_bound_smul data ht.le).mono lt.le)
  have val := upper y
  change mass P δ (t • u) y≤1 at val
  rw [mass_smul] at val
  have root := Real.sqrt_le_sqrt val
  rw [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le,Real.sqrt_one] at root
  rw [←div_eq_inv_mul,le_div_iff₀ hε]
  apply (le_of_mul_le_mul_left (a:=t) _ ht)
  calc
    t*(Real.sqrt (mass P δ u y)*ε) = (t*Real.sqrt (mass P δ u y))*ε := by ring
    _ ≤ 1*ε := mul_le_mul_of_nonneg_right root hε.le
    _ ≤ t*B := by simpa using lb

/-- The right-hand side is the norm of the actual physical forcing in
the space of bounded chart samples. -/
theorem uniform_weighted_forcing_norm {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ (P : BackgroundScale), SmallScale P ε → ∀ (u : OneForm), SmoothInCharts u →
      ∀ finite : Memℓp (forcingSample (P:=P) δ α (physicalForcing P δ u)) ∞,
      ∀ y : Resolved, Real.sqrt (mass P δ u y)≤C*‖forcingData finite‖ := by
  obtain ⟨ε,C,hε,hC,H⟩ := uniform_weighted_apriori hδ hδ' hα hα'
  exact ⟨ε,C,hε,hC,fun P small u hu finite => H P small u _ hu (norm_nonneg _) (forcingData_bound finite)⟩

theorem zero_forcing_rigidity {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (P : BackgroundScale), SmallScale P ε → ∀ (u : OneForm), SmoothInCharts u →
      ForcingBound P δ α (physicalForcing P δ u) 0 → u=0 := by
  obtain ⟨ε,C,hε,_,H⟩ := uniform_weighted_apriori hδ hδ' hα hα'
  refine ⟨ε,hε,fun P small u hu data => (bounded_zero_iff P δ u).mp (fun y => ?_)⟩
  have v := H P small u 0 hu le_rfl data y
  rw [mul_zero] at v
  exact le_of_not_gt (fun hp => (Real.sqrt_pos.mpr hp).not_ge v)

end Ricci5.Kummer.Concentration
