import Ricci5.KummerStrongQuadratic

/-! # Absorbing the first variation at the bolt -/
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

def Small (z : Y) : Prop :=
  ∀ j, Decays p 1 L.p.α
    (fun i y => (fee c (A i))⁻¹ * Parcel.load (A i) (run.change i) y j) z

theorem first (h : Tendsto (fun i => δ i / shrink (A i)) p (𝓝 0)) :
    Tendsto (fun i => (fee c (A i))⁻¹ * run.amplitude A i * δ i) p (𝓝 0) := by
  apply h.congr'
  filter_upwards with i
  change δ i / shrink (A i) = (fee c (A i))⁻¹ * Parcel.amp c (A i) * δ i
  rw [adjust]
  have := pos (A i)
  have := Parcel.positive (A i) c
  field_simp

theorem transfer (e : L.p.m = 1000) (u : 1300 ≤ c)
    (d : run.Decay A z δ) (h : Tendsto (fun i => δ i / shrink (A i)) p (𝓝 0)) :
    Small run A z :=
  d.2 _ (first run A h) (quadratic run A e u)

theorem inner_bound (Q : Core a) (e : L.p.m = 1000) :
    Dial.Interior.factor Q / shrink (.inr Q) ≤
      L.coef (2*L.U) 1 1 300 * root a.l ^ 2 := by
  have b := Setup.rate (d:=1) (e:=1) (w:=300) Q.focus.mem a.small
    (mul_pos (by norm_num) L.U_pos) Q.focus.positive.le (Dial.upper Q.focus)
    (by norm_num) (by rw [e]; norm_num)
  simp only [Real.rpow_one,Real.rpow_ofNat] at b
  change Q.mass / Q.focus.extent / (root a.l * Q.clockSize ^ 300) ≤ _
  have u := Q.clock_pos
  have l := Q.focus.long
  have r := positive a.small
  rw [show Q.mass / Q.focus.extent / (root a.l * Q.clockSize ^ 300) =
    Q.mass / (Q.focus.extent * Q.clockSize ^ 300) / root a.l by field_simp,
    div_le_iff₀ r,mul_assoc,←pow_succ,cube a.small]
  exact b

theorem inner (e : L.p.m = 1000) (u : 1300 ≤ c) (k : c+1 ≤ 2996)
    (m : z ∈ Convey.Zone) : Small run (fun i => .inr (R i)) z := by
  apply transfer run _ e u (Dial.core_decay run R m (by rw [e]; norm_num; linarith))
  have d := ((vanishes.comp run.small).pow 2).const_mul (L.coef (2*L.U) 1 1 300)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at d
  exact squeeze_zero' (Eventually.of_forall fun i =>
    div_nonneg (div_nonneg (R i).focus.positive.le (R i).focus.long.le)
      (pos (.inr (R i))).le) (Eventually.of_forall fun i => inner_bound (R i) e) d

end Ricci5.Strong
