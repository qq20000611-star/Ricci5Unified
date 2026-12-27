import Ricci5.KummerChannelPatch

/-! # Spacetime tiles assembled from a local frame and the ambient chart -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Channel

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open Matrix
variable {a b c : Law} {θ : Ix → Field}

open LocalCoords
variable {m n : Ix → Ix → Field}

open Motion LocalMetric
variable {p : Motion.Z}

variable {X : Type*} [TopologicalSpace X] {U₀ : Set ℝ} {w : ℝ × X}

variable {A B : Patch X} {l : A.Chart T α} {d : B.Chart T α}

namespace Patch

def tile (A : Patch X) (l : A.Chart T α) : World.Tile X where
  code := A.code l
  read := A.read l
  source := A.active l
  target := A.rangeSet l
  openS := A.op l
  openT := l.sheet.target.openSet.preimage pack_smooth.continuous
  forward := by
    intro w h
    change pack (w.1,A.code l w) ∈ l.R
    rw [A.code_eq]
    exact l.sheet.forward h.2
  back := fun _ h => A.pre l h
  left := by
    intro w h
    rw [read,A.code_eq,l.sheet.left h.2,A.map.left_inv h.1]
  right := by
    intro z h
    have v : pack z ∈ l.R := h
    rw [A.read_eq]
    have k := congrArg unpack ((A.code_eq l (A.map.symm (moveTo l.ψ (pack z)))).trans
      ((congrArg (moveTo l.φ) (A.map.right_inv (l.patch (l.sheet.backward v)))).trans
        (l.sheet.right v)))
    rw [unpack_back,unpack_back] at k
    exact congrArg Prod.snd k
  continuous := by
    intro w h
    have d := (l.sheet.move h.2).c.continuousAt.comp (A.map.continuousAt h.1)
    exact (HeatGauge.eu.symm.continuous.continuousAt.comp d.snd).continuousWithinAt
  inverse := by
    intro z h
    have v : pack z ∈ l.R := h
    have d := (l.sheet.back v).c.continuousAt.comp (f:=pack) pack_smooth.continuous.continuousAt
    exact ((A.map.symm.continuousAt (l.patch (l.sheet.backward v))).comp (f:=moveTo l.ψ ∘ pack) d).snd.continuousWithinAt
  metric := HeatGauge.field l.n

theorem trans_eq : (A.tile l).trans (B.tile d) =
    coordinates (thenMap (thenMap l.ψ (A.change B)) d.φ) := by
  funext z i
  change d.φ i (B.map (z.1,A.read l z)) = d.φ i (moveTo (A.change B) (moveTo l.ψ (pack z)))
  rw [A.read_eq,A.change_eq]

end Patch

end Ricci5.Channel
