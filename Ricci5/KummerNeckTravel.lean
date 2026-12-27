import Ricci5.KummerNeckPath

/-! # Comparison of physical time and transverse displacement with the original focus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Neck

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
variable {f : ∀ i, Focus (w.index i)}
open Kummer.Terminal Terminal.Mirror
namespace Stretch
variable (k : Stretch w σ δ f b T t)
include k

omit k in
theorem axis (i : ℕ) (z : Y) :
    (Survey.coord σ δ (center f) z i).2 0 = angle (f i).u (δ i) z := by
  change (axisPt _ + _ • z.2) 0 = _
  have h : axisPt (f i).u 0 = (f i).u := by simp [axisPt,AxisHeat.e]
  rw [PiLp.add_apply,PiLp.smul_apply,h,smul_eq_mul]; rfl

omit k in
theorem spin (i : ℕ) (z : Y) :
    Survey.axis w σ δ (center f) z i = actual (f i) (σ i) (δ i) z := by
  rw [Survey.axis,Outside.project,axis]
  rfl

theorem close (z : Y) :
    ∃ C > 0, ∀ᶠ i in p, ∀ h : atTime (σ i) (δ i) z ∈ Icc 0 (w.index i).T,
      Close (f i).pin (sample (f i) (σ i) (δ i) z h).pin (C*δ i) := by
  obtain ⟨B,v⟩ := k.age.delay z.1
  let C := |z.2 0| + Real.sqrt |B| + 1
  have t : B ≤ C^2 := by
    have a : Real.sqrt |B| ≤ C := by unfold C; linarith [abs_nonneg (z.2 0)]
    nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2,Real.sq_sqrt (abs_nonneg B),le_abs_self B]
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [v,k.age.pos] with i h u _
  rw [Focus.close]
  constructor
  · change |(f i).u+δ i*z.2 0-(f i).u| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos u,mul_comm]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith [Real.sqrt_nonneg |B|]) u.le
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right t (sq_nonneg _))

theorem distance (z : Y) :
    ∀ᶠ i in p, ρ (Survey.coord σ δ (center f) z i).2 = δ i * Outer.radius 0 z := by
  have b := k.small.mul_const (Outer.radius 0 z)
  rw [zero_mul] at b
  filter_upwards [k.age.pos,b.eventually (ge_mem_nhds physical.injective)] with i a u
  exact Survey.local_radius (f i).u a u

end Stretch

end Ricci5.Neck
