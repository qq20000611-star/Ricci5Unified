import Ricci5.KummerReductionPacket
import Ricci5.KummerReductionVariation

/-! # Hölder decay of each normalized term in the tensor source -/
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

theorem reference (d : Tendsto (fun i => g i * r i) p (𝓝 0)) (y w : Room) :
    Decays p T α (fun i t => g i * (M.input (F i t,δ i)).free Canvas.frame y w) z := by
  obtain ⟨u,j,k⟩ := m.converges
  exact measured (k.prod (Tracking.const m.small _ _ _)) (j.gain y w) m.rate d

theorem linear [FiniteDimensional ℝ D]
    (d : Tendsto (fun i => g i * δ i) p (𝓝 0)) (y w : Room) :
    Decays p T α (fun i t => g i * (M.input (F i t,δ i)).linear Canvas.frame (V i t) y w) z := by
  obtain ⟨u,j,k⟩ := m.converges
  obtain ⟨a,l⟩ := m.state
  exact measured ((k.prod l).prod (Tracking.const m.small _ _ _)) (j.factor a y w)
    (Eventually.of_forall fun _ => rfl) d

theorem high (d : Tendsto g p (𝓝 0)) (y w : Room) :
    Decays p T α (fun i t => g i * (M.input (F i t,δ i)).high Canvas.frame (V i t) y w
      (ε i • V i t)) z := by
  obtain ⟨u,j,k⟩ := m.converges
  obtain ⟨a,l⟩ := m.state
  have b := (((k.prod l).prod (Tracking.const m.small _ _ _)).prod
    (Tracking.const m.weight _ _ _)).comp ((j.high a y w).of_le
      (by simp : 1 ≤ (∞:WithTop ℕ∞)))
  apply ((Impulse.scalar_zero d T α z).mul b.control).congr
  exact Eventually.of_forall fun _ => mul_comm _ _

end Packet

end Ricci5.Reduction
