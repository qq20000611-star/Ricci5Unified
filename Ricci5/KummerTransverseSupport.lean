import Ricci5.KummerTransverseIntegral
import Ricci5.KummerBoltFrameDeck
import Ricci5.KummerRecenterRight

/-! # A single integrable envelope on the full angular and radial support -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms.FrameJet
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

def band : Set Space4 := coords '' tube 1

theorem compact : IsCompact band :=
  (isCompact_Icc.prod EguchiHanson.Link.compact_box).image coords_cont

theorem band_mem (h : coords q ∈ ALE.box) (l : q.1 ≤ 1) : coords q ∈ band :=
  ⟨q,⟨⟨le_of_lt h.1.1,l⟩,⟨le_of_lt h.1.2.1,le_of_lt h.1.2.2⟩,
    ⟨le_of_lt h.2.1.1,le_of_lt h.2.1.2⟩,⟨le_of_lt h.2.2.1,le_of_lt h.2.2.2⟩⟩,rfl⟩

def weight (q : EulerShell) := (ALE.rad 1 1)^5 * VolumeRead.price 1 q

theorem weight_int : Integrable weight VolumeRead.fixed := by
  have m := (VolumeRead.price_int zero_lt_one).1
  rw [one_pow] at m
  exact m.const_mul _

theorem weight_nn (q : EulerShell) : 0 ≤ weight q :=
  (mul_pos (pow_pos (ALE.rad_pos zero_lt_one _) _) (VolumeRead.price_pos zero_lt_one q)).le

theorem weight_ge (q : EulerShell) (k : coords q ∈ band) : 1 ≤ weight q := by
  obtain ⟨s,m,e⟩ := k
  have h : s.1 = q.1 := congrFun e 0
  have w : q.1 ∈ Icc (0:ℝ) 1 := h ▸ m.1
  rw [weight,VolumeRead.price,←mul_div_assoc,mul_one,le_div_iff₀
    (pow_pos (ALE.rad_pos zero_lt_one _) _),one_mul]
  unfold ALE.rad
  gcongr <;> first | exact w.1 | exact w.2

theorem restricted (k : Real.sqrt b ≤ 1/144) (w' : 1 < w) :
    4 * opening b < ALE.rad b w := by
  have u : opening b ^ 2 = Real.sqrt b := Real.sq_sqrt (Real.sqrt_nonneg _)
  have e : 4 * opening b ≤ 1 := by nlinarith
  apply e.trans_lt
  by_contra! l
  have h : 0 ≤ ALE.rad b w := Real.sqrt_nonneg _
  have m := pow_le_pow_left₀ h l 4
  rw [ALE.rad_four] at m
  nlinarith [sq_nonneg b]

end Ricci5.Transverse
