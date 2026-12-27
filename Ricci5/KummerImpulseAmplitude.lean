import Ricci5.KummerImpulseCut

/-! # The observation cost is bounded while the pulse is active -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Impulse

open Kummer Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix
open Weighted Metric Cylinder Upgrade
open Outside (duration duration_pos ρ component)
open Outer (physical angles)
open Reading Panel CapLens Optics
open Kummer.Main (Setup)
open BaseMetric (lateral height)
open Lens (zoom)
variable [FlatShape] {L : Setup} {c : ℝ} {a : Stage L} {n : ℕ} {j : J}
    {e : 0 ≤ c+1} {p : Ultrafilter ℕ} {z y : Y} {b : Bool} {x : E} {T t s r α : ℝ}
    {U : Tensor}

variable {B : ℕ → Stage L} (Q : ∀ i, Probe (B i))
open Kummer.Radial
open Tracking (Track)

def early (q : Probe a) := q.t ≤ 3*duration L/4
def amount (q : Probe a) (c : ℝ) := q.radius^2*q.gain c

theorem price (q : Probe a) (h : early q) (e : 0 ≤ c+1) :
    q.gain c ≤ physical.R / (Real.sqrt (duration L/4)) ^ (c+1) := by
  have d := duration_pos L
  have u : Real.sqrt (duration L/4) ≤ Reading.base L q.t q.x :=
    Real.sqrt_le_iff.mpr ⟨base_nonneg _ _ _,by
      rw [base_sq q.valid.marked]
      unfold early at h
      exact le_add_of_nonneg_of_le (sq_nonneg _) (by linarith)⟩
  rw [Probe.gain,Reading.weight,inv_div]
  refine div_le_div₀ (by linarith [physical.size]) (physical.dist_bound _)
    (Real.rpow_pos_of_pos (by positivity) _) ?_
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (u.trans
    (le_add_of_nonneg_right q.valid.regular.le)) e

theorem amplitude (h : ∀ᶠ i in p, early (Q i)) (e : 0 ≤ c+1) (z : Y) :
    Controlled p 1 L.p.α (fun i _ => amount (Q i) c) z := by
  obtain ⟨r,_,d⟩ := ultra_compact isCompact_Icc
    (h.mono fun i _ => (Q i).range)
  obtain ⟨s,_,f⟩ := ultra_compact isCompact_Icc
    (h.mono fun i u => show (Q i).gain c ∈ Icc _ _ from
      ⟨((Q i).compact_gain e).1,price (Q i) u e⟩)
  exact Lens.varying ((d.pow 2).mul f) _ _ _

theorem off (q : Probe a) (h : ¬early q) (m : z ∈ slab 1) :
    q.shift + q.radius^2*z.1 ∉ Icc (duration L/4) (duration L/2) := by
  intro u
  have b : q.t ≤ q.shift + q.radius^2 := q.valid.admits.right
  have d : q.radius^2 ≤ duration L/16 := span_small L _
  unfold early at h
  linarith [duration_pos L,u.2,mul_nonneg (sq_nonneg q.radius) m.1]

end Ricci5.Impulse
