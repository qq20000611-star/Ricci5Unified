import Ricci5.KummerWeakSymbolBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Smooth local coefficients and a single lower symbol bound on compact
subsets of a fixed chart. No bound is asserted across degeneration scales. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open private pf_smoothAt from Ricci5.KummerGlobalMongeDensity

theorem fluxMatrix_smooth (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (H : GaugeFrame) (i : ChartIndex) (ξ η : ChartDual) :
    ContDiffOn ℝ ∞ (fun x => M.fluxMatrixRow g H i x ξ η) i.domain := by
  intro x hx
  let F := i.atParam ⟨x,hx⟩
  apply ContDiffAt.contDiffWithinAt
  unfold fluxMatrixRow
  apply ContDiffAt.sum
  intro k _
  apply contDiffAt_const.mul
  unfold chartFluxPair
  apply ContDiffAt.sum
  intro l _
  exact (M.dualFlux_smooth h g (scalarDifferential_smooth M.atlas (H k).property) F l).mul
    contDiffAt_const

theorem wedgeMatrix_smooth (M : IndependentMarking) (i : ChartIndex) (k : Fin 3)
    (ξ η : ChartDual) :
    ContDiffOn ℝ ∞ (fun x => wedgeBracket (M.blockForm i x k) ξ η /
      (2 * Complex.normSq i.areaCoefficient)) i.domain := by
  intro x hx
  have b : ContDiffAt ℝ ∞ (fun t => M.blockForm i t k) x :=
    (M.marked_regular (e:=component k) rfl).smooth (i.atParam ⟨x,hx⟩)
  have d : ContDiffAt ℝ ∞ (fun _ : C2 => simpleTwo ξ η) x := contDiffAt_const
  exact ((((pf_smoothAt (d.add b)).sub (pf_smoothAt d)).sub (pf_smoothAt b)).div_const
    (2 * Complex.normSq i.areaCoefficient)).contDiffWithinAt

theorem compact_symbol_bound (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (i : ChartIndex)
    {K : Set C2} (hk : IsCompact K) (hi : K ⊆ i.domain) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ (ξ : ChartDual) (a : RealCovector),
      δ * ‖ξ‖ * ‖covChart a i x‖ ≤
        |chartFluxPair (M.dualFlux g a) i x ξ| + ∑ k, |M.chartWedgePair a k i x ξ| := by
  let B (b : ProbeBound) := {x | ∀ (ξ : ChartDual) (a : RealCovector),
      (1 / probeWeight b) * ‖ξ‖ * ‖covChart a i x‖ ≤
        |chartFluxPair (M.dualFlux g a) i x ξ| + ∑ k, |M.chartWedgePair a k i x ξ|}
  have mon : Monotone B := by
    intro a b ab x hx ξ u
    have step : 1 / probeWeight b ≤ 1 / probeWeight a :=
      div_le_div_of_nonneg_left zero_le_one (probeWeight_pos a)
        (add_le_add (Nat.cast_le.mpr ab.1) le_rfl)
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right step (norm_nonneg ξ)) (norm_nonneg _)) (hx ξ u)
  have loc : ∀ x ∈ K, ∃ b, B b ∈ 𝓝 x := by
    intro x hx
    obtain ⟨δ,hδ,bd⟩ := M.local_symbol_bound h g (i.atParam ⟨x,hi hx⟩)
    obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
    let b : ProbeBound := (n,∅)
    have step : 1 / probeWeight b ≤ δ := by
      apply (div_le_iff₀ (probeWeight_pos b)).mpr
      change 1 ≤ δ * ((n:ℝ)+1)
      nlinarith [(div_lt_iff₀ hδ).mp hn]
    refine ⟨b,?_⟩
    change ∀ᶠ t in 𝓝 x, t ∈ B b
    filter_upwards [bd] with t ht
    intro ξ u
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right step (norm_nonneg ξ)) (norm_nonneg _)) (ht ξ u)
  obtain ⟨b,hb⟩ := probe_cover hk B mon loc
  exact ⟨1 / probeWeight b,div_pos zero_lt_one (probeWeight_pos b),
    fun x hx => show x ∈ B b from interior_subset (hb hx)⟩

end Ricci5.Kummer.Forms.IndependentMarking
