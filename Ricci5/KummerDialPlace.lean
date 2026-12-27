import Ricci5.KummerDialRead

/-! # Admissibility of the inner chart at all points of every limiting cylinder -/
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
open Reading (shrink)
open AxialFamily (patch)
variable {C : ∀ n, Core (B n)} {d : Bool} {q : C2}
namespace Interior

variable (h : Core.Along p C o q)
include h

theorem place (z : Y) : Track p 1 L.p.α (fun i => plane (C i)) z
    (q+shrink L • lateral z.2) := by
  let g (v : C2 × E) := v.1 + shrink L • lateral v.2
  have f : ContDiff ℝ 1 g := by unfold g lateral; fun_prop
  exact ((Tracking.const h.plane _ _ z).prod (Tracking.space (p : Filter ℕ) 1 z L.p.holder)).comp f.contDiffAt

theorem clear (z : Y) : ∀ᶠ v in joint (p : Filter ℕ) 1 z, Clear (C v.1) v.2 := by
  have b := radiusSq_continuous.continuousAt.tendsto.comp (place h z).limit
  have u := h.collapse.comp (joint_fst (T:=1) (z:=z))
  have v := (h.band.smooth.continuousAt.tendsto.comp (h.mark z).limit).const_mul 64
  have a := (u.pow 2).mul b
  have d := u.mul b
  rw [zero_mul] at d
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_mul] at a
  exact (a.eventually (gt_mem_nhds AxialFamily.fits.pos)).and
    (d.eventually_lt v (mul_pos (by norm_num) h.band.scale_pos))

end Interior

end Ricci5.Dial
