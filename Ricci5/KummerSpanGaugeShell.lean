import Ricci5.KummerSpanGaugeCentral

/-! # Exterior weight in a distant normalized annulus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.SpanGauge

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
open Rescaling (Anchor Profile mass clock Estimate centerAt)
open CapScale (dilate)
open Heart (scale)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}
variable {Q : ℕ → C2}

namespace Family
variable (k : Family w f R Q)
include k

variable (a₀ : t ∈ Icc (0:ℝ) 1)
include a₀

variable (h : ∀ᶠ i in p, 16 * (f i).mass ≤ R i)
include h

theorem shell : Rescaling.Shell w.toArchive (start f R) R (Heart.base f) R (t,0) := by
  refine ⟨k.pos,k.small,(k.bounds a₀).mono (fun _ d => d.2.2.2),?_⟩
  filter_upwards [k.bounds a₀,h] with i b u
  linarith [b.2.1]

theorem exterior {q₀ : ℕ → C2} (a : Tendsto q₀ p (𝓝 q)) (d : flatNorm q = 1) (i₀ : Tip) :
    Exterior w.toArchive (start f R) R (gain c f R)
      (centerAt i₀ R (Heart.base f) R (fun i _ => q₀ i) (t,0)) (t,0) := by
  let X := centerAt i₀ R (Heart.base f) R (fun i _ => q₀ i) (t,0)
  have l (i : ℕ) : (X i) 0 = angle (Heart.base f i) (R i) (t,0) := Rescaling.axis _ _ _ _
  have v (i : ℕ) : shiftAt (X i) (R i) (t,0) = X i := by simp [shiftAt]
  have b₀ := k.shell a₀ h
  have j := b₀.distance a d i₀
  refine ⟨?_,⟨2,?_⟩,⟨2*4^(c+1),?_⟩⟩
  · filter_upwards [j,(k.timed a₀).center,b₀.large] with i b t₀ s
    rw [v]
    refine ⟨(Rescaling.positive w.toArchive _ _ _ _ i).trans_le (s.trans b.1),t₀,?_⟩
    change Mark.scale ((w.index i).path _ (Circle.exp ((X i) 0))) ≤ _
    rw [l]
    exact s.trans b.1
  · filter_upwards [j] with i b
    rw [v]
    change R i ≤ 2*ρ (Rescaling.corner _ _ _ _)
    linarith [b.1]
  filter_upwards [j,k.bounds a₀,k.pos,k.short] with i b u a h₀
  rw [v]
  have q : R i / 2 ≤ ρ (X i) ∧ ρ (X i) ≤ 4 * (R i/2) := b
  refine Optics.outer_cost e a.le (f i).pos ((half_pos a).trans_le q.1)
    (by linarith [q.1]) ?_ (by norm_num)
  rw [Reading.reach,Reading.base,l]
  change clock L (start f R) R (Heart.base f) (t,0) i + ρ (X i) ≤ _
  linarith [q.2,u.2.2.1,(f i).less]

end Family

end Ricci5.SpanGauge
