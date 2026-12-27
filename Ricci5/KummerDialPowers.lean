import Ricci5.KummerDialLight

/-! # The cubic gain over the fixed point budget -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Dial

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
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}

theorem upper (f : Focus a) : f.mass ≤ (2*L.U)*a.l*f.size^L.p.m := by
  rw [mul_assoc 2 L.U, mul_assoc 2]
  exact f.comparable.2.trans (mul_le_mul_of_nonneg_left
    (Setup.reference_upper f.mem a.small.le) (by norm_num))

def cost (c : ℝ) (f : Focus a) :=
  f.mass^3 / (f.extent^2 * f.size^(c+1)) / Safety.budget a.l

theorem cost_pos (c : ℝ) (f : Focus a) : 0 < cost c f :=
  div_pos (div_pos (pow_pos f.positive _) (mul_pos (sq_pos_of_pos f.long)
    (Real.rpow_pos_of_pos f.pos _))) (Safety.pos a.small)

theorem bound (k : 2*2+(c+1) ≤ (L.p.m:ℝ)*3) (f : Focus a) :
    cost c f ≤ L.coef (2*L.U) 3 2 (c+1) * a.l^((1:ℝ)/4) := by
  have q := Setup.rate (d:=3) (e:=2) (w:=c+1) f.mem a.small (mul_pos (by norm_num) L.U_pos)
    f.positive.le (upper f) (by norm_num) k
  have b : f.mass^3 / (f.extent^2*f.size^(c+1)) ≤ L.coef (2*L.U) 3 2 (c+1) * a.l^((3:ℝ)) := by
    simp only [Real.rpow_ofNat] at q ⊢
    exact q
  apply (div_le_iff₀ (Safety.pos a.small)).mpr
  unfold Safety.budget
  rw [mul_assoc,←Real.rpow_add a.small,show (1:ℝ)/4 + 11/4 = 3 by norm_num]
  exact b

theorem drop (k : 2*2+(c+1) ≤ (L.p.m:ℝ)*3)
    (m : Tendsto (fun n => (B n).l) p (𝓝[>] 0)) (H : ∀ n, Focus (B n)) :
    Tendsto (fun n => cost c (H n)) p (𝓝 0) := by
  have j := (tendsto_nhds_of_tendsto_nhdsWithin m).rpow_const
    (p:=(1:ℝ)/4) (Or.inr (by norm_num))
  have b := j.const_mul (L.coef (2*L.U) 3 2 (c+1))
  rw [Real.zero_rpow (by norm_num),mul_zero] at b
  exact squeeze_zero' (Eventually.of_forall fun n => (cost_pos c (H n)).le)
    (Eventually.of_forall fun n => bound k (H n)) b

end Ricci5.Dial
