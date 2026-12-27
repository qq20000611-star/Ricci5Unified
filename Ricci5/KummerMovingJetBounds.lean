import Ricci5.KummerPhysicalMetricTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! From convergence of the two-jets at arbitrary moving points,
extract one fixed ball with uniform first-order bounds on the inverse
entries and the first derivatives of the metric. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
namespace MetricBounds
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {m : MetricField} {α t L : ℝ} {S : Set E} {p x : E}

variable {g : ℕ → MetricField} {G : MetricField}

def MovingJets (p : E) (g : ℕ → MetricField) (G : MetricField) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x : ℕ → E, Tendsto x atTop (𝓝 p) →
    MetricTwoJetLimit atTop x p (g ∘ φ) G

theorem common_ball {P : ℕ → E → ℝ → Prop}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x : ℕ → E, Tendsto x atTop (𝓝 p) →
      ∀ᶠ n in atTop, P (φ n) (x n) n) :
    ∃ s L : ℝ, 0<s ∧ 0≤L ∧ ∀ᶠ n in atTop, ∀ x∈closedBall p s, P n x L := by
  simp only [eventually_atTop]
  by_contra! bad
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<r n := by unfold r; positivity
  choose φ hφ x hx ne using fun n => bad (r n) n (pos n) (Nat.cast_nonneg n) n
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have lim : Tendsto x atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => mem_closedBall.mp (hx n))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,hn⟩ := (h φ ht x lim).exists
  exact ne n hn

def FirstAt (f : E → ℝ) (x : E) (L : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ |f x|≤L ∧ ∀ j, |D f j x|≤L

def LowerBounds (m : MetricField) (x : E) (L : ℝ) : Prop :=
  ∀ i j, FirstAt (fun z => (m z)⁻¹ i j) x L ∧
    ∀ k, FirstAt (D (fun z => m z i j) k) x L

theorem eventually_small {a : ℕ → ℝ} {c : ℝ} (h : Tendsto a atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, |a n|≤n := by
  have large : ∀ᶠ n : ℕ in atTop, |c|+1≤(n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  exact (h.abs.eventually_lt_const (lt_add_one _)).and large |>.mono fun _ e => e.1.le.trans e.2

theorem along_first {f : ℕ → E → ℝ} {F : E → ℝ} {z : ℕ → E}
    (h : FirstJetLimit atTop z p f F) :
    ∀ᶠ n in atTop, FirstAt (f n) (z n) n :=
  h.diff.and ((eventually_small h.value).and
    (eventually_all.mpr fun j => eventually_small (h.partial_limit j)))

theorem lower_bounds (lim : MovingJets p g G) (pos : (G p).PosDef) :
    ∃ s L : ℝ, 0<s ∧ 0≤L ∧ ∀ᶠ n in atTop, ∀ x∈closedBall p s, LowerBounds (g n) x L := by
  refine common_ball (P:=fun n x L => LowerBounds (g n) x L) ?_
  intro φ ht x hx
  have J := lim φ ht x hx
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (along_first (FirstJetLimit.inv_entry J.entries pos.det_pos.ne' i j)).and
      (eventually_all.mpr fun k => along_first (J.derivatives k i j))

end MetricBounds
end Physical
end Ricci5.Kummer.Concentration
