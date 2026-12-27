import Ricci5.KummerHeartGrid

/-! # Uniformly comparable slow weights in a fixed core window -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

namespace Stamp
variable (m : Stamp w σ f v z)
include m

open Kummer.Terminal Terminal.Mirror

theorem distance : ∃ C > 0, ∀ᶠ i in p, ∀ h : atTime (σ i) (scale f i) z ∈ Icc 0 (w.index i).T,
    Close (f i).pin (sample (f i) (σ i) (scale f i) z h).pin (C*scale f i) := by
  obtain ⟨B,v⟩ := m.delay
  let C := |z.2 0| + Real.sqrt (|B|+|z.1|) + 1
  have t : B+|z.1| ≤ C^2 := by
    have a : Real.sqrt (|B|+|z.1|) ≤ C := by unfold C; linarith [abs_nonneg (z.2 0)]
    nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2,
      Real.sq_sqrt (show 0 ≤ |B|+|z.1| by positivity),le_abs_self B]
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [v,m.timed.pos] with i h u _
  rw [Focus.close]
  constructor
  · change |(f i).u+scale f i*z.2 0-(f i).u| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos u,mul_comm]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith [Real.sqrt_nonneg (|B|+|z.1|)]) u.le
  change |σ i + scale f i^2*z.1 - (f i).t| ≤ _
  rw [add_sub_right_comm,mul_pow]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (scale f i))]
  linarith [mul_le_mul_of_nonneg_right t (sq_nonneg (scale f i))]

theorem comparable : ∀ᶠ i in p,
    clock L σ (scale f) (base f) z i ≤ 2*(f i).size ∧
    (f i).size ≤ 2*clock L σ (scale f) (base f) z i := by
  obtain ⟨C,a,h⟩ := m.distance
  filter_upwards [m.timed.center,h,Neck.thin w (C:=4*C) (by positivity)] with i l q b
  have d : 4*C*scale f i ≤ (f i).size := (b (f i)).trans (f i).less
  let u := sample (f i) (σ i) (scale f i) z l
  change u.size ≤ 2*(f i).size ∧ (f i).size ≤ 2*u.size
  constructor <;> linarith [enlarge_size _ _ (q l),enlarge_size _ _ (q l).symm,(f i).pos]

theorem anchor : Anchor w.toArchive 1 σ (scale f) (base f) (gain c f) z 1 := by
  refine ⟨one_pos,m.timed,one_pos,m.ratio,2*2^(c+1),?_⟩
  filter_upwards [m.comparable,m.ratio.eventually (ge_mem_nhds one_lt_two)] with i d l
  have a := Rescaling.positive w.toArchive σ (scale f) (base f) z i
  rw [mul_div_assoc]
  exact Optics.cost e (f i).positive.le (f i).pos (Real.sqrt_nonneg _) a
    ((div_le_iff₀ a).mp l) d.1 (by norm_num)

end Stamp

end Ricci5.Heart
