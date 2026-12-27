import Ricci5.KummerProfilePartial

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform C³ control for an error equal, as a germ at each point,
to a small scalar times a smooth compact family of profiles. The
second profile parameter only needs to stay in a compact set. -/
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
open MetricBounds
namespace CutMetric
open HodgeAffine
local notation "D" => partialDeriv
local notation "ω" => (⊤ : ℕ∞)

variable {F : Variables → Mat} {A : MetricField} {c L : ℝ} {a : ℝ × ℝ} {x : E}

theorem profile_bound (d : ∀ i j, ContDiffAt ℝ ω (fun z => F z i j) (a,x))
    (h : A =ᶠ[𝓝 x] fun y => c • F (a,y))
    (b : ∀ i j l, |readAxis (fun z => F z i j) (a,x) l|≤L) :
    JetBoundAt x A (|c| * L) ∧ ThirdAt A x (|c| * L) := by
  have base (i j : I) : (fun y => A y i j) =ᶠ[𝓝 x] fun y => c * F (a,y) i j :=
    h.mono fun _ he => congrArg (fun G : Mat => G i j) he
  have sm (i j : I) : ContDiffAt ℝ 3 (fun y => A y i j) x := by
    have e : ContDiffAt ℝ ω (fun y => c * F (a,y) i j) x :=
      contDiffAt_const.mul ((d i j).comp x (contDiffAt_const.prodMk contDiffAt_id))
    exact (e.of_le (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞)≤⊤))).congr_of_eventuallyEq (base i j)
  have one (i j k : I) := axis_germ (base i j) (d i j) k
  have two (i j k l : I) := axis_germ (one i j k) (axis_smooth (d i j) k) l
  have three (i j k l u : I) := axis_germ (two i j k l)
      (axis_smooth (axis_smooth (d i j) k) l) u
  have use (i j : I) (l : Word) :
      |c * readAxis (fun z => F z i j) (a,x) l| ≤ |c| * L := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (b i j l) (abs_nonneg _)
  refine ⟨⟨fun i j => (sm i j).of_le (by norm_num),?_⟩,⟨sm,?_⟩⟩
  · intro op i j
    cases op with
    | value => rw [SpatialJet.eval,h.self_of_nhds]; exact use i j none
    | first k => rw [SpatialJet.eval,(one i j k).self_of_nhds]; exact use i j (some (k,none))
    | second k l =>
      rw [SpatialJet.eval,(two i j k l).self_of_nhds]
      exact use i j (some (k,some (l,none)))
  · intro i j k l u
    rw [(three i j k l u).self_of_nhds]
    exact use i j (some (k,some (l,some u)))

theorem compact_profile {K : Set Variables} {U : Set E} {g : ℕ → MetricField}
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hk : IsCompact K)
    (d : ∀ z∈K, ∀ i j, ContDiffAt ℝ ω (fun w => F w i j) z)
    (rep : ∀ᶠ n in atTop, ∀ x∈U, ∃ a : ℝ × ℝ, (a,x)∈K ∧
      g n =ᶠ[𝓝 x] fun y => t n • F (a,y)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x∈U, JetBoundAt x (g n) (e n) ∧ ThirdAt (g n) x (e n) := by
  obtain ⟨M,_,H⟩ := compact_axes hk d
  refine ⟨fun n => |t n| * M,by simpa using! ht.abs.mul_const M,?_⟩
  filter_upwards [rep] with n hn
  intro x hx
  obtain ⟨a,h,e⟩ := hn x hx
  exact profile_bound (d _ h) e (H _ h)

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
