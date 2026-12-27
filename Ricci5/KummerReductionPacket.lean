import Ricci5.KummerReductionModel

/-! # Normalized local data in joint space-time Hölder coordinates -/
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

structure Packet (p : Ultrafilter ℕ) (T α : ℝ) (z : Y) (M : Model D)
    (F : ℕ → Y → D) (V : ℕ → Y → Jet Room) (δ ε r : ℕ → ℝ) : Prop where
  converges : ∃ e, Ready M e ∧ Track p T α F z e
  state : ∃ h, Track p T α V z h
  small : Tendsto δ p (𝓝 0)
  weight : Tendsto ε p (𝓝 0)
  rate : ∀ᶠ v in joint p T z, M.price (F v.1 v.2,δ v.1) = r v.1

def source (M : Model D) (F : ℕ → Y → D) (V : ℕ → Y → Jet Room)
    (δ ε : ℕ → ℝ) (n : ℕ) (t : Y) :=
  (M.input (F n t,δ n)).source Canvas.frame (ε n • V n t)

def Accepts (p : Ultrafilter ℕ) (T : ℝ) (z : Y) (M : Model D)
    (F : ℕ → Y → D) (V : ℕ → Y → Jet Room) (δ ε : ℕ → ℝ) :=
  ∀ᶠ v in joint p T z, (M.input (F v.1 v.2,δ v.1)).Valid (ε v.1 • V v.1 v.2)

theorem measured {s : ℕ → ℝ} {P : ℕ → Y → D} {f b : D → ℝ}
    (m : Track p T α P z e) (a : Division.Factors f b e)
    (j : ∀ᶠ v in joint p T z, b (P v.1 v.2) = s v.1)
    (d : Tendsto (fun n => g n * s n) p (𝓝 0)) :
    Decays p T α (fun i y => g i * f (P i y)) z := by
  obtain ⟨Q,r,l⟩ := a
  have k := (m.comp (r.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞)))).control
  apply ((Impulse.scalar_zero d T α z).mul k).congr
  filter_upwards [j,m.limit.eventually l] with v u w
  change f (P v.1 v.2) = b (P v.1 v.2) * Q (P v.1 v.2) at w
  rw [w,u]
  ring

end Ricci5.Reduction
