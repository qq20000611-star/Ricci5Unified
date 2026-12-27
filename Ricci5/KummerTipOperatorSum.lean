import Ricci5.KummerTipwiseIso

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact decomposition of the weighted rough operator by marked tip.
On each patch all the differences except the one belonging to its tip
vanish. The source readings at the centres separate global sources. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric.ShiftedSlice Schauder

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

set_option maxHeartbeats 1200000 in
theorem tip_operator_sum_radius {ρ : ℝ}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (A : Tip → ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
    (act : ∀ t, ∀ c ∈ ball (1:ℝ) ρ, ∀ f u,
      MetricEquation (tipwisePath P p (fun j => if j = t then c else 1)) u f ↔ A t c u = f)
    {b : Tip → ℝ} (hit : b ∈ ball 1 ρ) (t₀ : Tip) :
    ∀ f u, MetricEquation (tipwisePath P p b) u f ↔
      ((∑ t, A t (b t)) - ((∑ t, A t 1) - A t₀ 1)) u = f := by
  have hits (t : Tip) : b t ∈ ball (1:ℝ) ρ :=
    mem_ball.mpr ((dist_le_pi_dist b (1 : Tip → ℝ) t).trans_lt (mem_ball.mp hit))
  have one : (1:ℝ) ∈ ball 1 ρ := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hit))
  let L := (∑ t, A t (b t)) - ((∑ t, A t 1) - A t₀ 1)
  intro f u
  have solve : MetricEquation (tipwisePath P p b) u (L u) := by
    intro y x hx
    let read := ((LinearMap.proj x : (E → E) →ₗ[ℝ] E).comp
      (patchReadLinear P (p y) (ν+2))).comp (TestSource.toForm (P:=P) (ν:=ν) (α:=α))
    let T := read.comp (ContinuousLinearMap.apply ℝ (TestSource P ν α) u).toLinearMap
    let row (c : ℝ) := roughOne (areaPath P p c y) ((p y).read P ν (WeightedC2.toForm u)) x
    have test (t : Tip) (c : ℝ) (hc : c ∈ ball (1:ℝ) ρ) :
        T (A t c) = row (if tipAt y = t then c else 1) :=
      ((act t c hc (A t c u) u).mpr rfl y x hx).symm
    have base (t : Tip) : T (A t 1) = row 1 := by simpa only [ite_self] using test t 1 one
    have cancel (v w z : E) : v - (w-z) = v - w + z := by abel
    change row (b (tipAt y)) = T L
    unfold L
    rw [map_sub, map_sub, map_sum, map_sum, cancel,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single (tipAt y)]
    · rw [test _ _ (hits _), ite_eq_left rfl, base, base, sub_add_cancel]
    · intro t _ ne
      rw [test _ _ (hits _), ite_eq_right (Ne.symm ne), base, sub_self]
    · simp
  constructor
  · intro h
    apply TestSource.toForm_injective P ν α
    apply patch_read_ext (ν:=ν+2) valid hd
    intro y
    exact (solve y _ (mem_ball_self hd)).symm.trans (h y _ (mem_ball_self hd))
  · intro h
    rw [← h]
    exact solve

theorem tip_operator_sum
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (A : Tip → ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
    (act : ∀ t, ∀ c ∈ ball (1:ℝ) (1/2), ∀ f u,
      MetricEquation (tipwisePath P p (fun j => if j = t then c else 1)) u f ↔ A t c u = f)
    {b : Tip → ℝ} (hit : b ∈ ball 1 (1/2)) (t₀ : Tip) :
    ∀ f u, MetricEquation (tipwisePath P p b) u f ↔
      ((∑ t, A t (b t)) - ((∑ t, A t 1) - A t₀ 1)) u = f :=
  tip_operator_sum_radius valid hd A act hit t₀

end Ricci5.Kummer.RealGeometry
