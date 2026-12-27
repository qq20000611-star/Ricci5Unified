import Ricci5.KummerChannelHeat
import Ricci5.KummerChannelEngine
import Ricci5.KummerWorldHeatSeed

/-! # Spacetime patches for the raw parabolic system -/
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

structure Patch (X : Type*) [TopologicalSpace X] where
  map : OpenPartialHomeomorph (ℝ × X) Y
  fst : ∀ p, (map p).1 = p.1
  fst' : ∀ y, (map.symm y).1 = y.1
  law : Law

namespace Patch
variable (A B : Patch X)

def change (i : Ix) (z : Y) := (B.map (A.map.symm z)).2 i

theorem change_eq (z : Y) : moveTo (A.change B) z = B.map (A.map.symm z) :=
  Prod.ext (by rw [B.fst,A.fst']; rfl) rfl

abbrev Chart (A : Patch X) (T α : ℝ) := Engine T α A.law A.map.target

def code (e : A.Chart T α) (w : ℝ × X) : Space5 := fun i => e.φ i (A.map w)

def read (e : A.Chart T α) (p : Motion.Z) : X := (A.map.symm (moveTo e.ψ (pack p))).2

theorem code_eq (e : A.Chart T α) (w : ℝ × X) :
    pack (w.1,A.code e w) = moveTo e.φ (A.map w) := by
  exact Prod.ext (A.fst _).symm rfl

theorem read_eq (e : A.Chart T α) (p : Motion.Z) :
    (p.1,A.read e p) = A.map.symm (moveTo e.ψ (pack p)) :=
  Prod.ext (by rw [A.fst']; rfl) rfl

def active (e : A.Chart T α) := A.map.source ∩ A.map ⁻¹' e.S
def rangeSet (e : A.Chart T α) := pack ⁻¹' e.R

theorem op (e : A.Chart T α) : IsOpen (A.active e) :=
  A.map.continuousOn.isOpen_inter_preimage A.map.open_source e.sheet.source.openSet

theorem pre (e : A.Chart T α) (v : p ∈ A.rangeSet e) :
    (p.1,A.read e p) ∈ A.active e := by
  have d := e.sheet.backward v
  rw [A.read_eq]
  exact ⟨A.map.map_target (e.patch d),show A.map (A.map.symm _) ∈ e.S by
    rwa [A.map.right_inv (e.patch d)]⟩

end Patch

end Ricci5.Channel
