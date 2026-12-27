import Ricci5.KummerNeckFrozen
import Ricci5.KummerNeckControl

/-! # Identification of every limiting principal part on the neck -/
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
namespace Stretch
variable (k : Stretch w σ δ f b T t)
include k

open Survey (origin)

omit k in
theorem symbol_eq (z : Y) (i : ℕ) :
    Survey.symbol w σ δ (center f) z i =
      Horizon.fieldJet fits (fun i => actual (f i) (origin (σ i) (δ i) z) (δ i))
        (fun i => origin (σ i) (δ i) z) δ (center f) i (Puncture.mark z) := by
  have m : atTime (origin (σ i) (δ i) z) (δ i) (Puncture.mark z) =
      atTime (σ i) (δ i) z := congrArg Prod.fst (Survey.shift (σ i) (δ i) (center f i) z)
  rw [Survey.symbol,spin,Horizon.fieldJet,actual,actual,m]
  rfl

theorem symbol : ∃ P : Twisted.Rotation, Mark.Band P.1 ∧ ∀ z ∈ Pipe.inside b T,
    Tendsto (Survey.symbol w σ δ (center f) z) p (𝓝 (Untwist.point P z)) := by
  obtain ⟨v,d,a⟩ := Grid.select p f
  have alt := Microscope.split_scales p (fun i => δ i^2) (fun i => (f i).mass)
    (k.age.pos.mono (fun i h => sq_pos_of_pos h)) (Eventually.of_forall fun i => (f i).positive)
  have band := Mark.allowed d
  rcases alt with tiny|⟨η,_,u⟩
  · refine ⟨(v,0),band,?_⟩
    intro z m
    have r := (k.point m).radius
    rw [flat_point v r]
    let σ₁ := fun i => origin (σ i) (δ i) z
    have g : Wide p f σ₁ δ 1 (Puncture.mark z) :=
      ⟨k.age.pos,w.small,tiny,k.age.delay (Puncture.bias z),(k.age.window (z:=z) m.1 m.2.1).maps⟩
    have l : 0 < flatNorm (0+lateral (Puncture.mark z).2) := by
      rw [zero_add,Survey.lateral_eq]
      exact sq_pos_of_pos r
    have j := (Horizon.of_wide g).annulus (X:=center f) (q₀:=fun _ => 0) (q:=0) fits σ₁
      (Survey.nearby (z:=Puncture.mark z) k.small k.age.pos r (fun i => (f i).u) 1)
      (Eventually.of_forall fun i => ⟨0,Survey.above (f i).u (δ i)⟩) k.small tendsto_const_nhds l
    exact (look j).congr (fun i => (symbol_eq z i).symm)
  refine ⟨(v,η),band,?_⟩
  intro z m
  have r := (k.point m).radius
  let σ₁ := fun i => origin (σ i) (δ i) z
  have h : Turning p f δ v η 0 := ⟨w.small,k.age.pos,a,band,u,k.inner⟩
  have g : Grid p f σ₁ δ 1 (Puncture.mark z) :=
    ⟨k.age.pos,h.slow,k.age.delay (Puncture.bias z),(k.age.window (z:=z) m.1 m.2.1).maps⟩
  have l : 0 < flatNorm (0+lateral (Puncture.mark z).2) := by
    rw [zero_add,Survey.lateral_eq]
    exact sq_pos_of_pos r
  have j := Twisted.track (X:=center f) (q₀:=fun _ => 0) (q:=0) fits h g
    (Survey.nearby (z:=Puncture.mark z) k.small k.age.pos r (fun i => (f i).u) 1)
    (Eventually.of_forall fun i => ⟨0,Survey.above (f i).u (δ i)⟩) tendsto_const_nhds l
  exact (look j).congr (fun i => (symbol_eq z i).symm)

end Stretch

end Ricci5.Neck
