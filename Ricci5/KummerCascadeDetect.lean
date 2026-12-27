import Ricci5.KummerCascadeComponents

/-! # All late-time equations detected by continuous affine tests -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cascade

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open WaveFront (left right Matches late)
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

variable {B δ s C : ℝ} {n : ℕ} {e : 0 ≤ c+1}
variable {N : Box L c l M B → Tensor} {j₀ : Box L c l M B} {p₀ : Ultrafilter (Box L c l M B)}
variable (q : Prepared L l) (r : B ≤ L.width)
include q r

open Loop (Blends Detects)
theorem Source.component (d : Source L c l M B N) (m : t ∈ Ioo (duration L/2) (duration L))
    (k : P ∈ A.chart.source) (i : J) :
    Detects (fun x y : Box L c l M B =>
      left L l (phase x) (state y) A t P i = right L l (phase x) (N x) (t,P) i) := by
  have g := (continuous_apply i).comp (d.right_cont q r ⟨(late m).1.le,m.2⟩ P)
  refine Loop.tests (A:=fun x y : Box L c l M B => left L l (phase x) (state y) A t P i)
    (B:=fun x _ => right L l (phase x) (N x) (t,P) i) ?_ (fun _ => g) ?_ g ?_ ?_
  · intro y
    exact (continuous_apply i).comp (left_cont q r m k (W:=fun _ => state y)
      (fun _ => y.property.1) continuous_const)
  · exact (continuous_apply i).comp (left_cont q r m k (W:=state)
      (fun y => y.property.1) state_cont)
  · intro x y z w a b _ _ _ e
    have h : state w = a • state y + b • state z := congrArg Prod.fst e
    dsimp only
    rw [h,WaveFront.affine q (ball r x) m k y.property.1 z.property.1]
    rfl
  intro x y z w a b _ _ l _
  rw [←add_mul,l,one_mul]

theorem Source.detect (d : Source L c l M B N) :
    Detects (fun x y : Box L c l M B =>
      Matches L l (phase x) (N x) (state y) (duration L)) := by
  unfold Matches
  apply Detects.all
  intro t
  apply Detects.all
  intro m
  apply Detects.all
  intro A
  apply Detects.all
  intro P
  apply Detects.all
  intro k
  simp only [funext_iff]
  exact Detects.all (d.component q r m k)

end Ricci5.Cascade
