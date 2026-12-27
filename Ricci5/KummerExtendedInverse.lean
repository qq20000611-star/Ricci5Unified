import Ricci5.KummerChartLinear
import Ricci5.KummerSolutionBoundLimit
import Ricci5.KummerApproximationNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Real linearity of the extension to bounded approximable data
follows from classical uniqueness. No choice of a linear smoothing
procedure, and no norm-density of smooth data, is needed. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

open ApproxSource
variable {P : BackgroundScale} {ν α δ C D : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

/-- A single inverse on all bounded approximable data, agreeing with the
intrinsic smooth inverse. It solves the equation in a fixed chart system. -/
structure ExtendedInverse (P : BackgroundScale) {ν α : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (δ C D : ℝ) extends SchauderInverse P lo ha hb δ C D where
  positive : 0 < δ
  extend : ApproxSource P lo ha hb →ₗ[ℝ] OneForm
  solves : ∀ f, BallSolution P patch ν α δ (C * ‖f‖) (D * ‖f‖) (extend f) (toForm f)

theorem SchauderInverse.extend_exists (G : SchauderInverse P lo ha hb δ C D)
    (hd : 0 < δ) (hc : 0 < C) (hD : 0 < D) :
    ∃ L : ExtendedInverse P lo ha hb δ C D, L.toSchauderInverse = G := by
  have exists_sol (f : ApproxSource P lo ha hb) :
      ∃ u, ChartSolution P G.patch ν δ u (toForm f) := by
    obtain ⟨u,hu⟩ := G.approximation hd hc hD (f.approx (lt_add_one ‖f‖))
    exact ⟨u,hu.classical⟩
  choose op sol using exists_sol
  let L : ApproxSource P lo ha hb →ₗ[ℝ] OneForm := {
    toFun := op
    map_add' f g := by
      have h := sol (f+g)
      rw [map_add] at h
      exact h.unique ((sol f).add (sol g)) hd
    map_smul' t f := by
      have h := sol (t • f)
      rw [map_smul] at h
      exact h.unique ((sol f).smul t) hd }
  refine ⟨⟨G,hd,L,?_⟩,rfl⟩
  intro f
  exact BallSolution.of_lt fun _ h => G.regularity hd hc hD (f.approx h) (sol f)

namespace ExtendedInverse
variable (L : ExtendedInverse P lo ha hb δ C D)

theorem iff_solution (f : ApproxSource P lo ha hb) (u : OneForm) :
    ChartSolution P L.patch ν δ u (toForm f) ↔ u = L.extend f := by
  constructor
  · exact fun h => h.unique (L.solves f).classical L.positive
  · rintro rfl
    exact (L.solves f).classical

theorem injective : Injective L.extend := by
  intro f g eq
  apply toForm_injective P lo ha hb
  have h := (L.solves f).classical
  rw [eq] at h
  exact h.source_unique (L.solves g).classical L.positive

theorem smooth (f : Covector P) :
    L.extend (ofSmooth lo ha hb f) = readForm (L.solve f) :=
  ((L.iff_solution (ofSmooth lo ha hb f) _).mp (L.toSchauderInverse.classical f)).symm

theorem difference (f g : ApproxSource P lo ha hb) :
    BallSolution P L.patch ν α δ (C*‖f-g‖) (D*‖f-g‖) (L.extend f - L.extend g)
      (toForm f - toForm g) := by
  rw [← map_sub,← map_sub]
  exact L.solves (f-g)

/-- A residual bound for a smooth trial form and data of possibly lower
regularity, on all the original balls of the same fixed cover. -/
theorem residual (b : Covector P) (f : ApproxSource P lo ha hb) :
    let e := ofSmooth lo ha hb (rough P b) - f
    BallSolution P L.patch ν α δ (C*‖e‖) (D*‖e‖) (readForm b - L.extend f)
      (readForm (rough P b) - toForm f) := by
  have h := L.difference (ofSmooth lo ha hb (rough P b)) f
  rw [L.smooth,L.left,toForm_ofSmooth] at h
  exact h

end ExtendedInverse

theorem cut_extended_inverse (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P ε → Nonempty (ExtendedInverse P lo ha hb δ C D) := by
  obtain ⟨ε,d,c,k,he,hd,h1,hc,hk,H⟩ := cut_schauder_inverse lo hi ha hb
  refine ⟨ε,d,c,k,he,hd,h1,hc,hk,?_⟩
  intro Q small
  obtain ⟨G⟩ := H Q small
  obtain ⟨L,_⟩ := G.extend_exists hd hc hk
  exact ⟨L⟩

end Ricci5.Kummer.RealGeometry
