import Ricci5.KummerReductionPieces

/-! # A single scale criterion for the full nonlinear error and its increment -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reduction

set_option synthInstance.maxSize 6000
open Kummer Kummer.CanonicalForm Kummer.Residual Kummer.AxisHeat
open Pencil
open Canvas (Room)
open Parametrix AtlasHeat Upgrade Cylinder Tracking
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : D} {T α : ℝ} {z : Y} {p : Ultrafilter ℕ} {δ ε g r : ℕ → ℝ}
  {F : ℕ → Y → D} {V : ℕ → Y → Jet Room} {h : Jet Room}

variable {M : Model D}

namespace Packet
variable (m : Packet p T α z M F V δ ε r)
include m

variable [FiniteDimensional ℝ D]
variable (a : Accepts p T z M F V δ ε)
    (l : Tendsto (fun i => g i*ε i*δ i) p (𝓝 0))
    (j : Tendsto (fun i => g i*ε i^2) p (𝓝 0))
include a l j

theorem difference (y w : Room) :
    Decays p T α (fun i t => g i * (source M F V δ ε i t y w +
      (M.input (F i t,δ i)).free Canvas.frame y w)) z := by
  have u := m.linear (g:=fun i => g i*ε i) l y w
  have v := m.high j y w
  apply (Decays.zero.sub (u.add v)).congr
  filter_upwards [a] with t h
  unfold source
  rw [Pencil.Input.normalized _ _ _ _ _ _ h]
  simp only [Pi.zero_apply]
  ring

theorem decay (d : Tendsto (fun i => g i * r i) p (𝓝 0)) (y w : Room) :
    Decays p T α (fun i t => g i * source M F V δ ε i t y w) z := by
  apply ((m.difference a l j y w).sub (m.reference d y w)).congr
  filter_upwards with t
  ring

omit l j in
theorem standard (v : ∀ᶠ i in p, 0 < ε i)
    (d : Tendsto (fun i => (ε i)⁻¹ * r i) p (𝓝 0)) (y w : Room) :
    Decays p T α (fun i t => (ε i)⁻¹ * source M F V δ ε i t y w) z := by
  refine m.decay (g:=fun i => (ε i)⁻¹) a ?_ ?_ d y w
  · apply m.small.congr'
    filter_upwards [v] with i h
    rw [inv_mul_cancel₀ h.ne',one_mul]
  apply m.weight.congr'
  filter_upwards [v] with i h
  rw [sq,←mul_assoc,inv_mul_cancel₀ h.ne',one_mul]

end Packet

end Ricci5.Reduction
