import Ricci5.KummerAxialRateControl

/-! # Every fixed radial annulus eventually lies in the weighted range -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {U : J → Field} {F : Field} {x : E} {z : Y} {r s t u v h : ℝ} {i : Ix} {j : J}
  {P : Fibre →L[ℝ] ℝ} {q : C2}

open Kummer.Main SpanGauge
open Microscope (sample Focus atTime angle)
open CapScale (dilate)
open Panel (Stage)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {A : Tensor}
    {f : Focus a} {i₀ : Tip} {d₀ : Bool}

open Upgrade Cylinder Heart
variable {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1} {T M t₀ : ℝ} {b : Bool}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f₀ : ∀ i, Focus (w.index i)}
    {V : ALE.Spin}

structure Ring (s : ℝ) (q : C2) : Prop where
  radius : 1 ≤ s
  bound : ‖q‖ ≤ 3
  unit : 2 < s → radiusSq q = 1

omit [FlatShape] in
theorem Ring.pos (y : Ring s q) : 0 < s := zero_lt_one.trans_le y.radius

theorem Ring.valid {g : Focus a} (y : Ring s q) (b : s^2*f.mass ≤ 1)
    (m : f.mass / g.mass ∈ Ioo (1/2:ℝ) 2) : SpanGauge.Range g (s*f.mass) q := by
  obtain ⟨k,u⟩ := m
  rw [lt_div_iff₀ g.positive] at k
  rw [div_lt_iff₀ g.positive] at u
  have a₀ := f.positive
  refine ⟨?_,?_,y.bound,fun h => y.unit ?_⟩
  · nlinarith [y.radius]
  · have r : s*f.mass ≤ Real.sqrt (64*g.mass) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_le_mul_of_nonneg_right b a₀.le,g.positive]
    rwa [Real.sqrt_mul (by norm_num),show Real.sqrt 64 = 8 by norm_num] at r
  exact lt_of_mul_lt_mul_right (by linarith : 2*f.mass < s*f.mass) a₀.le

omit [FlatShape] in
theorem shift_time (u r : ℝ) (z : Y) :
    atTime (Survey.origin u r z) r (Puncture.mark z) = atTime u r z :=
  congrArg Prod.fst (Survey.shift u r 0 z)

theorem conditions (k : Run w σ f₀ V b T t) (m : z.1 ∈ timeSet b T)
    (y : Ring s q) :
    ∀ᶠ i in p, ∀ h : atTime (σ i) (f₀ i).mass z ∈ Icc 0 (w.index i).T,
      SpanGauge.Range (sample (f₀ i) (σ i) (f₀ i).mass z h) (s*(f₀ i).mass) q ∧
      (sample (f₀ i) (σ i) (f₀ i).mass z h).size ≤ 2*(f₀ i).size := by
  have a₀ := (Heart.small w f₀).const_mul (s^2)
  rw [mul_zero] at a₀
  have a := k.stamp m
  filter_upwards [a₀.eventually (ge_mem_nhds zero_lt_one), a.comparable,
    a.ratio.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2<1)
      (by norm_num : (1:ℝ)<2))] with i l d r
  simp only [Rescaling.clock,Rescaling.mass,Heart.move,shift_time] at d r
  exact fun h => ⟨y.valid l r,d.1⟩

end Ricci5.AxialRate
