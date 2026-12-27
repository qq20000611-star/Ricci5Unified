import Ricci5.KummerDialTruncate

/-! # Limit positions and noncollapse on punctured cylinders -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Dial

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
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}

open BaseMetric (lateral height)
open AxialFamily (fits)
open Reading (shrink)
open Outside (Above)
namespace Annulus
variable {P : ∀ i, Probe (B i)} {q q₀ : C2} {b₀ : Tip} {η : ℝ}
    {X : ℕ → C2} {h₀ : ℕ → ℝ}

structure Polar (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) (X : ℕ → C2) (q : C2) : Prop where
  limit : Tendsto X p (𝓝 q)
  above : ∀ i, ∃ b, Above (P i).x b ((P i).radius • X i)

theorem extract (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) :
    ∃ X q, Polar p P X q := by
  obtain ⟨X,q,k,v⟩ := Horizon.axis_limit p (fun n => (P n).x) (fun n => (P n).radius)
    (fun n => (P n).valid.regular) (fun n => (P n).positive)
    (Eventually.of_forall fun n => (P n).scale)
  exact ⟨X,q,k,v⟩

namespace Polar
variable (g : Polar p P X q)
include g

theorem regular (m : z ∈ Convey.Zone) : 0 < flatNorm (plane q z) :=
  Horizon.Zone.distant (Eventually.of_forall fun i => (P i).place m.2.le)
    (Eventually.of_forall fun i => (P i).positive) (Eventually.of_forall g.above) g.limit

theorem locations (z : Y) :
    Track p 1 L.p.α (fun i => plane (X i)) z (plane q z) := by
  let A (v : C2 × E) := v.1 + lateral v.2
  have f : ContDiff ℝ 1 A := by unfold A lateral; fun_prop
  exact ((Tracking.const g.limit _ _ z).prod
    (Tracking.space (p : Filter ℕ) 1 z L.p.holder)).comp f.contDiffAt

theorem small (h : Tendsto (fun i => (P i).radius) p (𝓝 0)) (z : Y) :
    ∀ᶠ v in joint (p : Filter ℕ) 1 z,
      flatNorm ((P v.1).radius • plane (X v.1) v.2) < AxialFamily.patch := by
  have f : Continuous flatNorm := by unfold flatNorm; fun_prop
  have l := f.continuousAt.tendsto.comp ((h.comp joint_fst).smul (g.locations z).limit)
  rw [zero_smul,show flatNorm 0 = 0 by simp [flatNorm]] at l
  exact l.eventually (gt_mem_nhds fits.pos)

end Polar

end Annulus

end Ricci5.Dial
