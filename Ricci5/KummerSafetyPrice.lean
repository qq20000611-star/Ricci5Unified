import Ricci5.KummerSafetyBudget

/-! # Bounds on the weights at the centres of both types of observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}

open Reading (weight reach)
open Outer (physical)

def total (L : Setup) (c : ℝ) :=
  (2:ℝ)^(c+1)*constant L c + (3+physical.R)^c*2

theorem core (e : (L.p.m : ℝ)+1/2 ≤ c+1) (q : Core a) :
    a.l ≤ constant L c * q.gain c := by
  rw [CapLens.Core.gain,←mul_div_assoc]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (show 0 < q.clockSize from q.focus.pos) _)).mpr
  exact mass e q.focus

theorem outer (e : (L.p.m : ℝ)+1/2 ≤ c+1) (d : 0 ≤ c) (v : a.l ≤ 1) (q : Probe a) :
    a.l * weight L c q.t q.x ≤ total L c := by
  have m := q.valid.regular
  have k := q.focus.pos
  have w := nn L c
  have p := a.small
  have r : 0 < 3 + physical.R := by linarith [physical.size]
  have b : reach L q.t q.x = q.focus.size + ρ q.x := rfl
  unfold Reading.weight total
  rw [←mul_div_assoc,div_le_iff₀ m]
  rcases le_total (ρ q.x) q.focus.size with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : 0 ≤ (3+physical.R)^c*2)) m.le)
    have l : 0 < reach L q.t q.x := Reading.reach_pos _ _ m
    have u := Real.rpow_le_rpow l.le (show reach L q.t q.x ≤ 2*q.focus.size by linarith)
      (by linarith : 0 ≤ c+1)
    rw [Real.mul_rpow (by norm_num) k.le] at u
    refine (mul_le_mul_of_nonneg_left u p.le).trans ?_
    rw [mul_left_comm,mul_assoc]
    have y : q.focus.mass ≤ ρ q.x := q.valid.far
    exact mul_le_mul_of_nonneg_left ((mass e q.focus).trans
      (mul_le_mul_of_nonneg_left y w)) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by positivity : 0 ≤ (2:ℝ)^(c+1)*constant L c)) m.le)
  have l := Reading.reach_pos L q.t m
  have u := Real.rpow_le_rpow l.le (Reading.reach_le q.valid.marked q.x) d
  have t : reach L q.t q.x ≤ 2*ρ q.x := by linarith
  rw [Real.rpow_add_one l.ne',mul_assoc ((3+physical.R)^c)]
  exact (mul_le_of_le_one_left (by positivity) v).trans
    (mul_le_mul u t l.le (by positivity))

end Ricci5.Safety
