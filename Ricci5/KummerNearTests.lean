import Ricci5.KummerTestSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Only separations below a chosen fraction of the radius require
a new two-point estimate. The remaining pairs cost at most twice
the pointwise bound divided by that fraction to the Hölder power. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

def ValueTests (P : BackgroundScale) (ν B : ℝ) (u : OneForm) : Prop :=
  ∀ c h, 0 < h → h ≤ 1 → Admissible P h c → ∀ j, ∀ x ∈ closedBall (0:E) h,
    rowWeight (-(ν+1)) h c * |sourceValues P ν u c j x| ≤ B

def NearTests (P : BackgroundScale) (ν α θ B : ℝ) (u : OneForm) : Prop :=
  ∀ c h, 0 < h → h ≤ 1 → Admissible P h c → ∀ j, ∀ x ∈ closedBall (0:E) h,
    ∀ z ∈ closedBall (0:E) h, ‖x-z‖ < θ*h →
    rowWeight (-(ν+1)) h c * h^α * |sourceValues P ν u c j x - sourceValues P ν u c j z|
      ≤ B * ‖x-z‖^α

variable {P : BackgroundScale} {ν α θ B A : ℝ} {u : OneForm}

theorem TestBound.values (b : TestBound P ν α B u) : ValueTests P ν B u := by
  intro c h hh le ok j x hx
  rw [mul_comm]
  exact (le_div_iff₀ (rowWeight_pos _ hh c)).mp ((b.charts c h hh le ok j).1 x hx)

theorem TestBound.near (b : TestBound P ν α B u) (θ : ℝ) : NearTests P ν α θ B u := by
  intro c h hh le ok j x hx z hz _
  have pos := mul_pos (rowWeight_pos (-(ν+1)) hh c) (Real.rpow_pos_of_pos hh α)
  have e := (b.charts c h hh le ok j).2 x hx z hz
  rw [div_mul_eq_mul_div] at e
  rw [mul_comm _ (abs _)]
  exact (le_div_iff₀ pos).mp e

theorem ValueTests.far (v : ValueTests P ν A u) (ha : 0 ≤ α) (ht : 0 < θ)
    (hA : 0 ≤ A) {c : LocalPatch} {h : ℝ} (hh : 0 < h) (le : h ≤ 1)
    (ok : Admissible P h c) (j : I) {x z : E}
    (hx : x ∈ closedBall (0:E) h) (hz : z ∈ closedBall (0:E) h) (far : θ*h ≤ ‖x-z‖) :
    rowWeight (-(ν+1)) h c * h^α * |sourceValues P ν u c j x - sourceValues P ν u c j z|
      ≤ (2*A / θ^α) * ‖x-z‖^α := by
  have pos := rowWeight_pos (-(ν+1)) hh c
  have b := v c h hh le ok j
  have e := mul_le_mul_of_nonneg_left
    (abs_sub (sourceValues P ν u c j x) (sourceValues P ν u c j z)) pos.le
  rw [mul_add] at e
  have r := e.trans (add_le_add (b x hx) (b z hz))
  rw [← two_mul] at r
  have scale := Real.rpow_le_rpow (mul_pos ht hh).le far ha
  rw [Real.mul_rpow ht.le hh.le] at scale
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right r (Real.rpow_nonneg hh.le α)).trans
    ((show 2*A*h^α = 2*A / θ^α * (θ^α * h^α) by
      rw [← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht α).ne']).le.trans
        (mul_le_mul_of_nonneg_left scale (by positivity)))

theorem ValueTests.charts (v : ValueTests P ν A u) (n : NearTests P ν α θ B u)
    (ha : 0 ≤ α) (ht : 0 < θ) (hA : 0 ≤ A) :
    SourceCharts P ν α u (max A (max B (2*A/θ^α))) := by
  intro c h hh le ok j
  have pos := rowWeight_pos (-(ν+1)) hh c
  constructor
  · intro x hx
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    exact (v c h hh le ok j x hx).trans (le_max_left _ _)
  intro x hx z hz
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos pos (Real.rpow_pos_of_pos hh α))).mpr
  rw [mul_comm (abs _)]
  have nn := Real.rpow_nonneg (norm_nonneg (x-z)) α
  rcases lt_or_ge ‖x-z‖ (θ*h) with small|large
  · exact (n c h hh le ok j x hx z hz small).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) nn)
  · exact (v.far ha ht hA hh le ok j hx hz large).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) nn)

end Ricci5.Kummer.RealGeometry
