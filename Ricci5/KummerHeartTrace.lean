import Ricci5.KummerHeartInterior

/-! # The field has a zero initial trace with one-sided parabolic regularity -/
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

namespace Run
variable (k : Run w σ f v b T t)
include k

theorem edge (h : b = true) (x : E) : Stamp w σ f v (0,x) := by
  have l := k.age.delay 0
  simp only [mul_zero,add_zero] at l
  exact ⟨k.age.edge h x,l,k.direction,k.central⟩

theorem second (h : b = true) (x : E) (i₀ : Tip) (d₀ : Bool) (j : J) :
    Second 1 L.p.α (solution w σ f i₀ d₀ j) (0,x) :=
  ((k.edge h x).jets i₀ d₀ j).regular L.p.holder one_pos

theorem trace (h : b = true) (i₀ : Tip) (d₀ : Bool) (j : J) (x : E) :
    solution w σ f i₀ d₀ j (0,x) = 0 := by
  have a := ((k.edge h x).jets i₀ d₀ j).lower.value.point (k.age.edge h x).member
  refine tendsto_nhds_unique a (tendsto_const_nhds.congr' ?_)
  filter_upwards with i
  rw [field,read (t:=scale f i) (f i).positive,k.age.begins h,Pi.zero_apply,atTime,
    mul_zero,add_zero,Reframe.record,Reframe.plate,(w.reply i).zero,map_zero,map_zero]
  simp

end Run

end Ricci5.Heart
