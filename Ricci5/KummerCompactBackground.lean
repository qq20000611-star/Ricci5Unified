import Ricci5.KummerCompactC3

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On a fixed compact set of the rescaled cap, the cutoff background
is eventually exactly the Eguchi--Hanson metric in a neighbourhood of
every point. Consequently the ordinary metric error controls the
physical correction and its two-jet, with the same error bound. -/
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
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

open MetricBounds CapBlowup
variable {P : ℕ → BackgroundScale} {r : ℝ}

theorem background_on_compact (h : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (K : Set E) (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x∈K, rescale (P n) (background (P n)) =ᶠ[𝓝 x] gram 1 := by
  obtain ⟨M,H⟩ := hk.exists_bound_of_continuousOn
    (radiusSq_continuous.comp coord.symm.continuous).continuousOn
  have lim : Tendsto (fun n => (P n).a^2/(P n).S*M) atTop (𝓝 0) := by
    simpa using! h.mul_const M
  filter_upwards [lim.eventually_lt_const one_pos] with n hn
  intro x hx
  apply background_germ
  have a : radiusSq (coord.symm x) ≤ M := (le_abs_self _).trans (H x hx)
  rw [div_mul_eq_mul_div,div_lt_one (P n).hS] at hn
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_lt hn

theorem same_jet_bound {x : E} {A B : MetricField} {t : ℝ}
    (jet : JetBoundAt x A t) (h : B =ᶠ[𝓝 x] A) : JetBoundAt x B t := by
  have component (i j : I) : (fun y => B y i j) =ᶠ[𝓝 x] fun y => A y i j :=
    h.mono fun _ hy => congrArg (fun m : Mat => m i j) hy
  refine ⟨fun i j => (jet.smooth i j).congr_of_eventuallyEq (component i j),?_⟩
  intro op i j
  rw [op.eval_congr (component i j)]
  exact jet.bound op i j

theorem compact_cap {m : ℕ → Bool → MetricField}
    (h : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (lim : ∀ i, CompactC3 univ (fun n => rescale (P n) (m n i)) (scaledCap r)) :
    SmallCorrection P r m := by
  intro i K hk
  obtain ⟨t,ht,T⟩ := lim i K hk (subset_univ _)
  refine ⟨t,ht,?_⟩
  filter_upwards [T,background_on_compact h K hk] with n hn bg
  intro x hx
  apply same_jet_bound (hn x hx).1
  filter_upwards [bg x hx] with y hy
  rw [CapBlowup.split (P n) r (m n i),hy,scaledCap,add_sub_cancel_left]

theorem compact_flat {Ω : Set E} {m : ℕ → MetricField}
    (lim : CompactC3 Ω m (FlatCone.flatMetric r)) : FlatCone.FlatControl Ω r m := by
  intro K hk sub
  obtain ⟨t,ht,T⟩ := lim K hk sub
  exact ⟨t,ht,T.mono fun _ hn x hx => (hn x hx).1⟩

theorem cap_third {m : ℕ → MetricField}
    (lim : CompactC3 univ m (scaledCap r)) : LocalThird univ m := by
  apply lim.third isOpen_univ
  intro x _ i j
  have d : ContDiff ℝ (⊤ : ℕ∞) (fun z => scaledCap r z i j) :=
    contDiff_const.mul (gram_smooth one_pos i j)
  exact d.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞)≤⊤))

theorem flat_third {Ω : Set E} {m : ℕ → MetricField} (ho : IsOpen Ω)
    (lim : CompactC3 Ω m (FlatCone.flatMetric r)) : LocalThird Ω m :=
  lim.third ho (fun _ _ _ _ => contDiffAt_const)

end Physical
end Ricci5.Kummer.Concentration
