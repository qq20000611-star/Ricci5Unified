import Ricci5.KummerDualComponentBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A moving-point estimate implies simultaneous bounds on a fixed
closed ball, using the same radius for all late members and components. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

def ValueAt (p : R) (m : ℕ → R → Mat) (v : ℕ → R → R) : Prop :=
  ∃ s U : ℝ, 0<s ∧ 0≤U ∧ ∀ᶠ n in atTop, ∀ x∈closedBall p s, (m n x).PosDef →
    ∀ j, |v n x j|≤U

theorem value_at {m : ℕ → R → Mat} {v : ℕ → R → R}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x : ℕ → R, Tendsto x atTop (𝓝 p) →
      ∃ U : ℝ, ∀ᶠ n in atTop, (m (φ n) (x n)).PosDef → ∀ j, |v (φ n) (x n) j|≤U) :
    ValueAt p m v := by
  unfold ValueAt
  simp only [eventually_atTop]
  by_contra! bad
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<r n := by dsimp [r]; positivity
  choose φ hφ x hx hp' j hj using fun n => bad (r n) n (pos n) (Nat.cast_nonneg n) n
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have lim : Tendsto x atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => mem_closedBall.mp (hx n))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨U,b⟩ := h φ ht x lim
  have late : ∀ᶠ n : ℕ in atTop, U≤(n:ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)
  obtain ⟨n,hu,hn⟩ := (late.and b).exists
  exact (hj n).not_ge ((hn (hp' n) (j n)).trans hu)

theorem metric_value {m : ℕ → R → Mat} {G : R → Mat} {v : ℕ → R → R} {x : ℕ → R}
    {w : ℕ → ℝ} {z : ℝ} (J : MetricTwoJetLimit atTop x p m G)
    (lim : Tendsto w atTop (𝓝 z)) (hz : 0<z)
    (le : ∀ᶠ n in atTop, w n * Dilation.dualLength (m n (x n)) (v n (x n)) ≤ 1) :
    ∃ U : ℝ, ∀ᶠ n in atTop, (m n (x n)).PosDef → ∀ j, |v n (x n) j|≤U :=
  along_control (A:=G p) (m:=fun n => m n (x n)) (b:=fun n => v n (x n))
    (fun i => (J.entries i i).value) lim hz le

end Physical
end Ricci5.Kummer.Concentration
