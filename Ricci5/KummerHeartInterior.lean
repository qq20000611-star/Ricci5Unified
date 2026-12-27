import Ricci5.KummerHeartDomain

/-! # The complete homogeneous equation at each interior point -/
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

theorem band : Mark.Band v := Mark.allowed k.direction

theorem area : PeriodFrame.magnitude v = 1 := k.direction.1

theorem member : t ∈ timeSet b T := ⟨k.age.member,k.age.start⟩

theorem stamp (a : z.1 ∈ timeSet b T) :
    Stamp w (move σ (scale f) z) f v (Puncture.mark z) :=
  ⟨k.age.window a.1 a.2,k.age.delay (Puncture.bias z),k.direction,k.central⟩

theorem control (a : z.1 ∈ timeSet b T) (i₀ : Tip) (d₀ : Bool) (j : J) :
    Puncture.Bound p L.p.α (field w σ f i₀ d₀ j) z := by
  rw [Puncture.Bound,translate]
  exact ((k.stamp a).jets i₀ d₀ j).envelope

theorem converges (a : z.1 ∈ timeSet b T) (i₀ : Tip) (d₀ : Bool) (j : J) :
    Puncture.Convergence p (field w σ f i₀ d₀ j) z := (k.control a i₀ d₀ j).converges L.p.holder

theorem regular (a : z.1 ∈ timeSet b T) (i₀ : Tip) (d₀ : Bool) (j : J) :
    Puncture.Regular (solution w σ f i₀ d₀ j) z := (k.converges a i₀ d₀ j).regular

theorem equation (a : z.1 ∈ timeSet b T) (i₀ : Tip) (d₀ : Bool) (j : J) :
    Horizon.eval (state v z) (solution w σ f i₀ d₀) j z = 0 := by
  let D := move σ (scale f) z
  have m := k.stamp a
  apply tendsto_nhds_unique (Horizon.current (W:=fun i l => field w σ f i₀ d₀ l i)
    (z:=z) (m.law i₀ d₀) (k.converges a i₀ d₀) j)
  apply (m.homogeneous (Puncture.marked z) i₀ d₀ j).congr'
  filter_upwards with i
  have h : (fun l => field w D f i₀ d₀ l i) =
      (fun l => Puncture.window z (field w σ f i₀ d₀ l i)) := by
    funext l
    exact (congrFun (translate σ f i₀ d₀ l z) i).symm
  exact (congrArg (fun U => Horizon.eval _ U j (Puncture.mark z)) h).trans
    (Survey.eval _ _ _ _)

end Run

end Ricci5.Heart
