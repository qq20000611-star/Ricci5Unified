import Ricci5.KummerCapReadReflect

/-! # Even and odd factors in a moving moment -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {f : ι → Field}
  {A : Form C2} {M : ℝ}

variable [FlatShape] {H : ι → View} {D : ι → Data} {U : Tensor}
  {W : ι → Tensor} {F : View} {R : Data}

open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
variable {P₀ : BaseMetric.Path}

omit [FlatShape] in
theorem parity {f : ℝ → ℝ} (h : ∀ r, f (-r) = f r) (r : ℝ) :
    deriv f r = -deriv f (-r) ∧ deriv (deriv f) r = deriv (deriv f) (-r) := by
  have p (r : ℝ) : deriv f r = -deriv f (-r) := by
    simpa only [funext h] using deriv_comp_neg f r
  refine ⟨p r,?_⟩
  have k : (fun r => deriv f (-r)) = -deriv f := funext fun r => by
    rw [p (-r),neg_neg,Pi.neg_apply]
  exact neg_injective (by simpa only [k,deriv.neg] using deriv_comp_neg (deriv f) r)

omit [FlatShape] in
theorem drift_neg {v : Spin} (m : Mark.Band v) (t s r : ℝ)
    (A B : Bool → C2 → Form C2) :
    Recenter.drift v t (-s) r (BoltFrame.material A) (BoltFrame.material (-B)) =
      Recenter.drift v t s r (BoltFrame.material A) (BoltFrame.material B) := by
  rw [Transverse.drift_eq m,Transverse.drift_eq m]
  congr 1
  funext i
  rw [← neg_one_smul ℝ B]
  simp only [Transverse.rawSide,Transverse.material_scale,Transverse.Kernel.scale]
  ring

end Ricci5.CapRead
