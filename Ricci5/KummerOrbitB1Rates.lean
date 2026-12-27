import Ricci5.KummerOrbitEHCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instB1RatesTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C ε : ℝ} {a : ModeConstants c C}

omit flatShapeData in
theorem MixedInteriorBounds.transport {ι κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ι → Set Labels} {δ : ι → ℝ} {F : ι → Labels → C2 → E} {n k : ℕ} {r : ℝ}
    (h : MixedInteriorBounds T δ F n k r) (p : κ → ι) {η : κ → ℝ} {B : ℝ}
    (bp : 0 ≤ B) (le : ∀ i, δ (p i) ≤ B * η i) :
    MixedInteriorBounds (T ∘ p) η (F ∘ p) n k r := by
  obtain ⟨L,lp,bd⟩ := h
  refine ⟨L*B,mul_nonneg lp bp,?_⟩
  intro i u hu j hj x hx
  obtain ⟨l,b⟩ := bd (p i) u hu j hj x hx
  have f := (mul_le_mul_of_nonneg_left (le i) lp).trans_eq (mul_assoc _ _ _).symm
  exact ⟨l.trans f,fun y hy α hα => (b y hy α hα).trans
    (mul_le_mul_of_nonneg_right f (by positivity))⟩

abbrev ModePoint (a : ModeConstants c C) (ε : ℝ) := GluingChart a ε × Tip

def ModePoint.read (i : ModePoint a ε) := i.1.mode i.2

def ModePoint.decay (i : ModePoint a ε) := i.1.z.a^2 / radiusAt i.1.z.a i.1.z.y ^ 4

theorem ModePoint.comparison (a : ModeConstants c C) (ε : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ModePoint a ε, i.read.weight ≤ B * i.decay := by
  obtain ⟨D,_,rad⟩ := RealGeometry.GaugeWeight.radius_upper
  refine ⟨max (D^2) 1,by positivity,?_⟩
  intro i
  let z := i.1.z
  let s := radiusAt z.a z.y
  have ap := z.ha
  have sp : 0 < s := ap.trans_le (radius_lower ap z.y)
  have le : s ≤ D := rad ap i.1.le_one z.y
  change normalWeight z i.2 ≤ max (D^2) 1 * (z.a^2 / s^4)
  unfold normalWeight
  split
  · calc
      _ = s^2 * (z.a^2 / s^4) := by change z.a^2 / s^2 = _; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_max_of_le_left (pow_le_pow_left₀ sp.le le 2)) (by positivity)
  · exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)

theorem mode_decay_mixed (a : ModeConstants c C) (ε : ℝ) (n k : ℕ) :
    MixedInteriorBounds (fun _ : ModePoint a ε => a.ball) ModePoint.decay
      (ModeChart.omega ∘ ModePoint.read) n k (1/4) ∧
    MixedInteriorBounds (fun _ : ModePoint a ε => a.ball) ModePoint.decay
      (ModeChart.tensor ∘ ModePoint.read) n k (1/4) := by
  obtain ⟨_,bp,bd⟩ := ModePoint.comparison a ε
  exact ⟨(a.omega_bounds n k (by constructor <;> norm_num)).transport ModePoint.read bp bd,
    (a.tensor_bounds n k le_rfl).transport ModePoint.read bp bd⟩

theorem GluingChart.weight_formula (i : GluingChart a ε) :
    i.wt = i.z.a ^ (117/32:ℝ) / radiusAt i.z.a i.z.y ^ (5/4:ℝ) := rfl

theorem EHChart.rate (i : EHChart a ε) :
    i.amount ≤ i.g.z.a^2 + i.g.z.a^(77/32:ℝ) :=
  le_add_of_nonneg_right (Real.rpow_nonneg i.g.z.ha.le _)

end Ricci5.Kummer.Forms.IndependentMarking
