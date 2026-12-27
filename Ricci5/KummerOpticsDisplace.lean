import Ricci5.KummerOpticsPrice

/-! # Comparison estimates on enlarged exterior observations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

open Outside (ρ component project duration)
open Lens (zoom)
open Microscope (atTime Focus)
variable (w : GroupData (L:=L) e p n)
variable {σ δ g₀ : ℕ → ℝ} {X : ℕ → E} {s C₀ C₁ : ℝ}

open Kummer.Terminal Terminal.Mirror
variable (q : Probe a)

theorem displace (m : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    Close q.focus.pin (Microscope.sample q.focus q.shift q.radius z (q.valid.maps m)).pin
      (2*q.radius) := by
  rw [Focus.close]
  have h := q.positive
  constructor
  · change |q.focus.u + q.radius*z.2 0 - q.focus.u| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos h,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ _).trans d)) h.le
  change |q.shift + q.radius^2*z.1 - q.focus.t| ≤ _
  have u : 0 ≤ z.1 ∧ z.1 ≤ 1 := m
  rw [abs_le]
  obtain ⟨a,b⟩ := abs_le.mp q.delay
  constructor <;> nlinarith [mul_nonneg (sq_nonneg q.radius) u.1,
    mul_le_of_le_one_right (sq_nonneg q.radius) u.2]

theorem charge (e : 0 ≤ c+1) (m : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    |q.gain c * weight L c (atTime q.shift q.radius z) (shiftAt q.x q.radius z)|
      ≤ 2*(3:ℝ)^(c+1) := by
  have g := q.valid.separate d
  change ρ q.x / 2 < ρ (shiftAt q.x q.radius z) ∧ ρ (shiftAt q.x q.radius z) < 2*ρ q.x at g
  have h := enlarge_size _ _ (displace q m d)
  change base L (atTime q.shift q.radius z) (shiftAt q.x q.radius z) ≤ base L q.t q.x + 2*(2*q.radius) at h
  rw [Probe.gain,Reading.weight,inv_div]
  refine outer_cost e q.valid.regular.le (reach_pos _ _ q.valid.regular)
    (q.valid.clear d) (by linarith [g.1]) ?_ (by norm_num)
  unfold Reading.reach
  linarith [g.2,q.large,base_nonneg L q.t q.x,q.positive]

theorem timed_probe (P : ∀ i, Probe (w.index i)) (h : z ∈ slab 1) :
    Timed p 1 (time w) (fun i => (P i).shift) (fun i => (P i).radius) z :=
  ⟨Eventually.of_forall fun i => (P i).positive,h,
    (joint_snd.eventually self_mem_nhdsWithin).mono fun y m => (P y.1).valid.maps m⟩

end Ricci5.Optics
