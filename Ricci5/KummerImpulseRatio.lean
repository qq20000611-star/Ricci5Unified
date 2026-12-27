import Ricci5.KummerImpulseSilence

/-! # Uniform control of the cutoff argument in moving exterior windows -/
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

def posn (q : Probe a) (y : Y) := q.x + q.radius • y.2
def size (_q : Probe a) := Outside.width L a.l
def argument (q : Probe a) (y : Y) := ρ (posn q y)/size q

theorem wide (q : Probe a) : 0 < size q := Outside.width_pos L a.small

theorem lip (q : Probe a) (h : ρ q.x ≤ 4*size q) (d : Near z y r) (v : 0 < r) :
    |argument q y - argument q z| ≤ r := by
  have s := wide q
  have l : q.radius ≤ size q := by linarith [q.large,q.positive]
  have u : ‖posn q y - posn q z‖ ≤ r * size q := by
    rw [posn,posn,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos q.positive,mul_comm]
    exact mul_le_mul d.space l q.positive.le v.le
  rw [argument,argument,← sub_div,abs_div,abs_of_pos s,div_le_iff₀ s,abs_le]
  have a : ρ (posn q y) ≤ ρ (posn q z) + ‖posn q y - posn q z‖ := physical.dist_lip _ _
  have b : ρ (posn q z) ≤ ρ (posn q y) + ‖posn q z - posn q y‖ := physical.dist_lip _ _
  rw [norm_sub_rev] at b
  constructor <;> linarith

theorem ratio (m : ‖z.2‖ < 2) (h : ∀ᶠ i in p, ρ (Q i).x ≤ 4*size (Q i)) :
    Controlled p 1 1 (fun i => argument (Q i)) z := by
  refine ⟨{y | ‖y.2‖ ≤ 2},mem_nhdsWithin_of_mem_nhds
    (continuousAt_snd.norm.eventually (ge_mem_nhds m)),8,by norm_num,?_⟩
  filter_upwards [h] with i b
  constructor
  · intro y v
    have a : ρ (posn (Q i) y) < 2*ρ (Q i).x := ((Q i).valid.separate (z:=y) v).2
    rw [argument,abs_of_nonneg (div_nonneg (physical.radius.nn _) (wide _).le),
      div_le_iff₀ (wide _)]
    linarith
  intro x _ y _ r u n
  rw [Real.rpow_one]
  exact (lip _ b n u).trans (by linarith)

end Ricci5.Impulse
