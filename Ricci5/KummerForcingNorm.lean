import Ricci5.KummerPhysicalCubes
import Mathlib.Analysis.Normed.Lp.lpSpace

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A supremum norm on chart values and signed Hölder difference quotients
of the physical first-order forcing. -/
noncomputable section
open Set Metric
open scoped ENNReal
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Schauder

abbrev RowFamily := LocalPatch → I → E → ℝ

/-- Cap and shell rows already contain the physical scale to the power
1-δ. In flat windows the available radius supplies the missing weight. -/
def rowWeight (δ h : ℝ) : LocalPatch → ℝ
  | .core .. | .shell .. => 1
  | .window _ => h^(1-δ)

theorem rowWeight_pos (δ : ℝ) {h : ℝ} (hh : 0<h) (c : LocalPatch) : 0<rowWeight δ h c := by
  cases c <;> first | exact one_pos | exact Real.rpow_pos_of_pos hh _

def ForcingBound (P : BackgroundScale) (δ α : ℝ) (F : RowFamily) (B : ℝ) : Prop :=
  ∀ c h, 0<h → h≤1 → Admissible P h c → ∀ k,
    (∀ x∈closedBall (0:E) h, |F c k x|≤B/rowWeight δ h c) ∧
    HolderOn (F c k) (closedBall 0 h) α (B/(rowWeight δ h c*h^α))

theorem ForcingBound.mono {P δ α F B B'} (H : ForcingBound P δ α F B) (le : B≤B') :
    ForcingBound P δ α F B' := by
  intro c h hh h1 ok k
  obtain ⟨v,d⟩ := H c h hh h1 ok k
  have w := rowWeight_pos δ hh c
  refine ⟨fun x hx => (v x hx).trans (div_le_div_of_nonneg_right le w.le),?_⟩
  intro x hx y hy
  exact (d x hx y hy).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right le (mul_pos w (Real.rpow_pos_of_pos hh α)).le) (Real.rpow_nonneg (norm_nonneg _) _))

structure ForcingCube (P : BackgroundScale) where
  chart : LocalPatch
  radius : ℝ
  positive : 0<radius
  small : radius≤1
  valid : Admissible P radius chart

inductive ForcingSample (P : BackgroundScale) where
  | value (cube : ForcingCube P) (k : I) (x : closedBall (0:E) cube.radius)
  | difference (cube : ForcingCube P) (k : I) (x y : closedBall (0:E) cube.radius)

def forcingSample {P : BackgroundScale} (δ α : ℝ) (F : RowFamily) : ForcingSample P → ℝ
  | .value c k x => rowWeight δ c.radius c.chart*F c.chart k x
  | .difference c k x y => (rowWeight δ c.radius c.chart*c.radius^α)*
      (F c.chart k x-F c.chart k y)/‖x.val-y.val‖^α

abbrev ForcingSpace (P : BackgroundScale) := lp (fun _ : ForcingSample P => ℝ) ∞

/-- Bounded physical chart data as an element of the usual Banach space
of bounded real functions on all permitted tests. -/
def forcingData {P : BackgroundScale} {δ α : ℝ} {F : RowFamily}
    (finite : Memℓp (forcingSample (P:=P) δ α F) ∞) : ForcingSpace P := ⟨_,finite⟩

theorem forcingBound_iff_samples {P : BackgroundScale} {δ α B : ℝ} {F : RowFamily} (hB : 0≤B) :
    ForcingBound P δ α F B ↔ ∀ t : ForcingSample P, |forcingSample δ α F t|≤B := by
  constructor
  · intro H t
    cases t with
    | value c k x =>
      have w := rowWeight_pos δ c.positive c.chart
      rw [forcingSample,abs_mul,abs_of_pos w,mul_comm]
      exact (le_div_iff₀ w).mp ((H _ _ c.positive c.small c.valid k).1 x x.property)
    | difference c k x y =>
      by_cases eqn : x.val=y.val
      · simp [forcingSample,eqn,hB]
      have scale := mul_pos (rowWeight_pos δ c.positive c.chart) (Real.rpow_pos_of_pos c.positive α)
      have dist := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr eqn)) α
      have d := (H _ _ c.positive c.small c.valid k).2 x x.property y y.property
      rw [forcingSample,abs_div,abs_mul,abs_of_pos scale,abs_of_pos dist,div_le_iff₀ dist]
      calc
        _ ≤ (rowWeight δ c.radius c.chart*c.radius^α)*((B/(rowWeight δ c.radius c.chart*c.radius^α))*‖x.val-y.val‖^α) :=
          mul_le_mul_of_nonneg_left d scale.le
        _ = _ := by
          let a := rowWeight δ c.radius c.chart*c.radius^α
          change a*(B/a*_) = _
          have e : a*(B/a)=B := by field_simp [show a≠0 from scale.ne']
          rw [←mul_assoc,e]
  · intro H c h hh h1 ok k
    let cube : ForcingCube P := ⟨c,h,hh,h1,ok⟩
    have w := rowWeight_pos δ hh c
    have scale := mul_pos w (Real.rpow_pos_of_pos hh α)
    refine ⟨?_,?_⟩
    · intro x hx
      have v := H (.value cube k ⟨x,hx⟩)
      change |rowWeight δ h c*F c k x|≤B at v
      rw [abs_mul,abs_of_pos w,mul_comm] at v
      exact (le_div_iff₀ w).mpr v
    · intro x hx y hy
      by_cases eqn : x=y
      · subst y; rw [sub_self,abs_zero]; exact mul_nonneg (div_nonneg hB scale.le) (Real.rpow_nonneg (norm_nonneg _) _)
      have dist := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr eqn)) α
      have d := H (.difference cube k ⟨x,hx⟩ ⟨y,hy⟩)
      change |(rowWeight δ h c*h^α)*(F c k x-F c k y)/‖x-y‖^α|≤B at d
      rw [abs_div,abs_mul,abs_of_pos scale,abs_of_pos dist,div_le_iff₀ dist,mul_comm (rowWeight δ h c*h^α)] at d
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ scale).mpr d

theorem finite_forcing_iff {P : BackgroundScale} {δ α : ℝ} {F : RowFamily} :
    Memℓp (forcingSample (P:=P) δ α F) ∞ ↔ ∃ B : ℝ, 0≤B ∧ ForcingBound P δ α F B := by
  rw [memℓp_infty_iff]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨max 0 b,le_max_left _ _,(forcingBound_iff_samples (le_max_left _ _)).mpr (fun t => ?_)⟩
    exact (hb (mem_range_self t)).trans (le_max_right _ _)
  · rintro ⟨B,hB,H⟩
    exact ⟨B,fun _ ⟨t,e⟩ => e ▸ (forcingBound_iff_samples hB).mp H t⟩

theorem forcingData_bound {P : BackgroundScale} {δ α : ℝ} {F : RowFamily}
    (finite : Memℓp (forcingSample (P:=P) δ α F) ∞) :
    ForcingBound P δ α F ‖forcingData finite‖ :=
  (forcingBound_iff_samples (norm_nonneg _)).mpr fun t => lp.norm_apply_le_norm ENNReal.top_ne_zero (forcingData finite) t

end Ricci5.Kummer.Concentration
