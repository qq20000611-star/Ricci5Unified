import Ricci5.KummerSpokeAll

/-! # The stronger weight for nonlinear differences in all moving charts -/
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

def root (l : ℝ) := l^((1:ℝ)/3)
def allowance (l : ℝ) := root l * Safety.budget l
def span : RingAt a → ℝ := Sum.elim Spoke.size Core.clockSize
def shrink (q : RingAt a) := root a.l * span q ^ 300
def fee (c : ℝ) (q : RingAt a) := allowance a.l / Parcel.gain (c+300) q

omit [FlatShape] in
theorem positive (d : 0 < l) : 0 < root l := Real.rpow_pos_of_pos d _
omit [FlatShape] in
theorem paid (d : 0 < l) : 0 < allowance l := mul_pos (positive d) (Safety.pos d)

omit [FlatShape] in
theorem cube (d : 0 < l) : root l ^ 3 = l := by
  unfold root
  rw [←Real.rpow_mul_natCast d.le]
  norm_num

omit [FlatShape] in
theorem vanishes : Tendsto root (𝓝[>] 0) (𝓝 0) := by
  have g : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have k := g.rpow_const (p:=(1:ℝ)/3) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at k
  exact k

theorem span_pos (q : RingAt a) : 0 < span q := by
  cases q with
  | inl P => exact Spoke.pos P
  | inr C => exact C.clock_pos

theorem pos (q : RingAt a) : 0 < shrink q :=
  mul_pos (positive a.small) (pow_pos (span_pos q) _)

omit [FlatShape] in
theorem scale (d : 0 < r) (c : ℝ) : r^(c+300+1) = r^(c+1) * r^300 := by
  rw [show c+300+1 = c+1+((300:ℕ):ℝ) by norm_num; ring, Real.rpow_add d,
    Real.rpow_natCast]

theorem raised (c : ℝ) (q : RingAt a) :
    Parcel.gain (c+300) q * span q ^ 300 = Parcel.gain c q := by
  cases q with
  | inl P =>
    change ((Spoke.size P^(c+300+1) / ρ P.x)⁻¹) * Spoke.size P^300 =
      (Spoke.size P^(c+1) / ρ P.x)⁻¹
    rw [scale (Spoke.pos P)]
    have := Spoke.pos P
    rw [inv_div,inv_div]
    field_simp
  | inr C =>
    change C.mass / C.clockSize^(c+300+1) * C.clockSize^300 = C.mass / C.clockSize^(c+1)
    rw [scale C.clock_pos]
    have := C.clock_pos
    field_simp

theorem adjust (c : ℝ) (q : RingAt a) :
    fee c q = Parcel.amp c q * shrink q := by
  unfold fee allowance Parcel.amp shrink
  rw [←raised c q]
  have := span_pos q
  have := Parcel.pos q (c+300)
  field_simp

theorem fee_pos (c : ℝ) (q : RingAt a) : 0 < fee c q :=
  div_pos (paid a.small) (Parcel.pos _ _)

end Ricci5.Strong
