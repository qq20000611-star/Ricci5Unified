import Ricci5.KummerHeartTime
import Ricci5.KummerHeartInitial

/-! # Classical parabolic regularity across the initial face -/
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

omit [FlatShape]

theorem past_reg (h : 0 < z.1) (l : Puncture.Regular F z) :
    Puncture.Regular (past F) z := by
  have q : (fun t => past F (t,z.2)) =ᶠ[𝓝 z.1] fun t => F (t,z.2) := by
    filter_upwards [lt_mem_nhds h] with t u using ite_eq_left (le_of_lt u)
  have u : AtlasHeat.slice (past F) z.1 = AtlasHeat.slice F z.1 :=
    funext fun _ => ite_eq_left h.le
  refine ⟨u.symm ▸ l.space,l.time.congr_of_eventuallyEq q,
    l.value.congr_of_eventuallyEq (past_after h),l.rate.congr_of_eventuallyEq ?_,?_,?_⟩
  · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with y t
    exact tempo_congr (past_after t)
  · intro i
    rw [past_ds]
    exact (l.first i).congr_of_eventuallyEq (past_after h)
  intro i j
  rw [past_ds,past_ds]
  exact (l.second i j).congr_of_eventuallyEq (past_after h)

theorem negative (h : z.1 < 0) : Puncture.Regular (past F) z := by
  have q : (fun t => past F (t,z.2)) =ᶠ[𝓝 z.1] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h] with t u using ite_eq_right (not_le.mpr u)
  have u : AtlasHeat.slice (past F) z.1 = fun _ => 0 :=
    funext fun _ => ite_eq_right h.not_ge
  refine ⟨by rw [u]; fun_prop,(differentiableAt_const _).congr_of_eventuallyEq q,
    continuousAt_const.congr_of_eventuallyEq (past_before h),
    (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq ?_,?_,?_⟩
  · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with y t
    rw [tempo_congr (past_before t)]
    simp [Puncture.tempo]
  · intro i
    rw [past_ds]
    exact continuousAt_const.congr_of_eventuallyEq (past_before h)
  intro i j
  rw [past_ds,past_ds]
  exact continuousAt_const.congr_of_eventuallyEq (past_before h)

theorem middle (k : Fraction α) (q : ∀ x, Second 1 α F (0,x))
    (a : ∀ x, F (0,x) = 0) (d : ∀ x, rate 1 F (0,x) = 0) (x : E) :
    Puncture.Regular (past F) (0,x) := by
  have h (y : E) : Smooth 1 F (0,y) :=
    (q y).smooth.self_of_nhdsWithin (by norm_num [slab])
  have u : AtlasHeat.slice (past F) (0:ℝ) = AtlasHeat.slice F 0 :=
    funext fun _ => ite_eq_left le_rfl
  refine ⟨by change ContDiffAt ℝ 2 (AtlasHeat.slice (past F) 0) x; rw [u]; exact (h x).space,
    (join (h x) (a x) (d x)).differentiableAt,past_cont ((q x).value.zero.cont k) (a x),
    past_rate h a d ((q x).time.cont k),?_,?_⟩
  · intro i
    rw [past_ds]
    exact past_cont (((q x).value.one i).cont k) (ds_zero a i x)
  intro i j
  rw [past_ds,past_ds]
  exact past_cont ((((q x).space j).one i).cont k) (ds_zero (ds_zero a j) i x)

end Ricci5.Heart
