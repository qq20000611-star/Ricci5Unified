import Ricci5.KummerStrongPrice

/-! # Uniform suppression of the quadratic error in the stronger norm -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Strong

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}
open Dial.Annulus (time place plane)
open BaseMetric (lateral)
open Reading (reach)
variable {F G : Focus a} {P : ∀ i, Probe (B i)} {Q : Probe a}
   {y : Y} {K h : ℝ} {q : C2} {X : ℕ → C2}

variable (run : Parcel.Run L c p) (A : ∀ n, RingAt (run.index n))
  (W : ∀ n, Probe (run.index n)) (R : ∀ n, Core (run.index n))

def charge (L : Setup) (c : ℝ) := max (Safety.constant L c) (Safety.total L c)

theorem cover (q : RingAt a) (h : (L.p.m:ℝ)+1/2 ≤ c+1) (u : 0 ≤ c) (v : a.l ≤ 1) :
    a.l ≤ charge L c * Parcel.gain c q := by
  cases q with
  | inr C =>
    exact (Safety.core h C).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (C.gain_pos c).le)
  | inl P =>
    change a.l ≤ charge L c * (Reading.weight L c P.t P.x)⁻¹
    rw [←div_eq_mul_inv,le_div_iff₀ (P.valid.positive c)]
    exact (Safety.outer h u v P).trans (le_max_right _ _)

theorem quadratic_bound (q : RingAt a) (e : L.p.m = 1000) (u : 1300 ≤ c) (v : a.l ≤ 1) :
    (fee c q)⁻¹ * Parcel.amp c q ^ 2 ≤ charge L (c-300) * a.l^((17:ℝ)/12) := by
  have d := cover q (c:=c-300) (by rw [e]; norm_num; linarith) (by linarith) v
  have k := raised (c-300) q
  rw [sub_add_cancel] at k
  have h := Parcel.positive q c
  have b := pos q
  have j := Parcel.pos q c
  have r := positive a.small
  have x := span_pos q
  have l := a.small
  have eq : Safety.budget a.l = a.l^((17:ℝ)/12)*a.l*root a.l := by
    unfold Safety.budget root
    rw [←Real.rpow_add_one l.ne',←Real.rpow_add l]
    norm_num
  rw [adjust,show (Parcel.amp c q * shrink q)⁻¹ * Parcel.amp c q ^ 2 =
     Parcel.amp c q / shrink q by field_simp]
  unfold Parcel.amp shrink
  rw [←k] at d
  rw [eq,div_le_iff₀ (by positivity),div_le_iff₀ j]
  convert mul_le_mul_of_nonneg_right d (mul_nonneg
    (Real.rpow_pos_of_pos l ((17:ℝ)/12)).le r.le) using 1 <;> ring

theorem quadratic (e : L.p.m = 1000) (u : 1300 ≤ c) :
    Tendsto (fun i => (fee c (A i))⁻¹ * run.amplitude A i ^ 2) p (𝓝 0) := by
  have b := ((tendsto_nhds_of_tendsto_nhdsWithin run.small).rpow_const
    (p:=(17:ℝ)/12) (Or.inr (by norm_num))).const_mul (charge L (c-300))
  rw [Real.zero_rpow (by norm_num),mul_zero] at b
  apply squeeze_zero' (Eventually.of_forall fun i =>
    mul_nonneg (inv_pos.mpr (fee_pos c (A i))).le (sq_nonneg _)) _ b
  filter_upwards [run.small.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))] with i h
  exact quadratic_bound (A i) e u (le_of_lt h)

end Ricci5.Strong
