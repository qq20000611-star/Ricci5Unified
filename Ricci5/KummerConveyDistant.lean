import Ricci5.KummerConveyPair

/-! # Exterior jets under a change of the truncation time -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Convey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens Rescaling
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.Terminal Terminal.Mirror Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {B : ℕ → Stage L} {a : Stage L} {i : ℕ}
    {σ δ θ g : ℕ → ℝ} {X : ℕ → E} {z : Y} {t r : ℝ} {j : J} {U : Tensor}

namespace Pair
variable (k : Pair w B)
include k

def Far (w : Batch (L:=L) e p n) (Q : ∀ i, Probe (B i)) (z : Y) :=
  ∀ᶠ i in p, mass w.toArchive (fun i => (Q i).shift) (fun i => (Q i).radius) (fun i => (Q i).x 0)
    z i ≤ ρ (shiftAt (Q i).x (Q i).radius z)

variable (Q : ∀ i, Probe (B i))

theorem timed (h : z ∈ slab 1) :
    Timed p 1 (Optics.time w.toArchive) (fun i => (Q i).shift) (fun i => (Q i).radius) z :=
  ⟨Eventually.of_forall fun i => (Q i).positive,h,(joint_snd.eventually
    self_mem_nhdsWithin).mono fun y m => k.time ((Q y.1).valid.maps m)⟩

theorem distant (h : z ∈ slab 1) (m : ‖z.2‖ ≤ 2) (d : Far w Q z)
    (b : Bool) (j : J) :
    Good p 1 L.p.α z b (view w (fun i => Sum.inl (Q i)) b j) := by
  have a : Exterior w.toArchive (fun i => (Q i).shift) (fun i => (Q i).radius)
      (fun i => (Q i).gain c) (fun i => (Q i).x) z := by
    refine ⟨?_,⟨1,?_⟩,⟨2*(3:ℝ)^(c+1),Eventually.of_forall fun i => charge (Q i) e h m⟩⟩
    · filter_upwards [d] with i v
      refine ⟨(Q i).valid.clear m,k.time ((Q i).valid.maps h),?_⟩
      change Mark.scale ((w.index i).path _ (Circle.exp (((Q i).x+(Q i).radius • z.2) 0))) ≤ _
      rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      exact v
    filter_upwards with i
    rw [one_mul]; exact (Q i).place m
  apply (exterior w.toArchive (k.timed Q h) one_pos a b j).congr
  filter_upwards with y
  rw [view,read_inl]
  exact mul_assoc _ _ _

end Pair

end Ricci5.Convey
