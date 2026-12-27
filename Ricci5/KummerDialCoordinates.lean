import Ricci5.KummerDialControl

/-! # Actual locations in the inner observation at parabolic scale -/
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

variable (Q : Core a)
def plane (z : Y) := Q.p + shrink L • lateral z.2
def ink (z : Y) := normalized Q.focus Q.shift Q.radius z
def factor := Q.mass / Q.focus.extent

theorem lat (z : Y) : lateral (Q.locate.act z).2 = Q.mass • plane Q z := by
  change lateral (flat (Q.mass • Q.p,Q.u) + (shrink L * Q.mass) • z.2) = _
  simp only [lateral,map_add,map_smul,flat.symm_apply_apply,Prod.fst_add,Prod.smul_fst,
    plane,smul_add,smul_smul,mul_comm (shrink L) Q.mass]

theorem clock (z : Y) : height (Q.locate.act z).2 = angle Q.focus.u Q.radius z := by
  change height (flat (Q.mass • Q.p,Q.u) + Q.radius • z.2) = _
  simp only [height,map_add,map_smul,flat.symm_apply_apply,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  rfl

theorem phase_eq (z : Y) (m : z ∈ slab 1) : (ink Q z).value = Q.normalized z := by
  rw [ink,value (s:=Q.shift) (r:=Q.radius) (Q.maps m) Q.focus,Q.normalized_eq]

theorem scale (z : Y) (m : z ∈ slab 1) :
    Q.mass^2 • Q.normalized z =
      (Rhythm.line L a.l a.H (Q.locate.act z).1 (height (Q.locate.act z).2)).value := by
  rw [clock,←phase_eq Q z m]
  exact (related Q.focus Q.shift Q.radius Q.mass z).val

end Interior

end Ricci5.Dial
