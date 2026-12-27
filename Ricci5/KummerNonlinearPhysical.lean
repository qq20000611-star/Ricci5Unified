import Ricci5.KummerNonlinearUniform

/-! # The physical projected forcing satisfies the cap bound at every time -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Nonlinear

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Focus)
open Cascade (Universe force phase state)
open Outside (duration)
open AxialFamily (fits)
variable {e : 0 ≤ c+1} {δ : ℝ} {x₀ : Point}

variable (b₀ : OnStage L e δ s)
include b₀
theorem weighted (d : Universe L c l (Safety.budget l)) :
    WaveFront.Controlled L e l s (Safety.budget l*δ) (phase d) (Rhythm.residual d) := by
  intro a f g h
  have m : state d ∈ Pond.states L c a.l (Safety.budget a.l) := by
    rw [f]; exact d.property.1
  have u := (b₀ a h (state d) m).1
  rw [f,g] at u
  exact u

theorem cap_bound (v : Pond.Prepared L l) (k : Rhythm.Safe L c l (Safety.budget l))
    (x : 0 < l) (h : l < s) (d : Universe L c l (Safety.budget l)) (j₀ : Fin 3) :
    L.CapBound l (phase d) (force Rhythm.residual d j₀) (Depot.constant L c) := by
  intro u m
  have t := Cascade.start m
  obtain ⟨T,⟨a,f,g,y,w⟩,r⟩ :=
    ((v.phase h (Cascade.ball le_rfl d)).and (eventually_mem_set.mpr (Ioo_mem_nhdsLT t.2))).exists
  have l₀ : u.1-L.b ∈ Icc 0 a.T := ⟨t.1,g.symm ▸ r.1.le⟩
  let F : Focus a := ⟨_,u.2,l₀⟩
  have j : F.pin = u := by simp [Microscope.Focus.pin,F]
  have u₀ : state d ∈ Pond.states L c a.l (Safety.budget a.l) := by
    rw [f]; exact d.property.1
  have q := (b₀ a w (state d) u₀).2 F j₀
  rw [Microscope.Focus.mass_eq,j,f,y] at q
  refine Terminal.Source.congr q ?_
  intro v₀ p₀
  have p₁ : v₀ ∈ L.domain := ⟨p₀.1.1, (sub_nonneg.mp p₀.2.2.1).trans_lt m.2⟩
  rw [rhs,f,y]
  exact (Offset.force v k (Safety.pos x).le d j₀ p₁).symm

end Ricci5.Nonlinear
