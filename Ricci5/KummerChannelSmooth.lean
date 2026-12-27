import Ricci5.KummerChannelMorph
import Ricci5.KummerHeatGaugeRaw

/-! # Regularity of transitions between independently solved heat charts -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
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

def plain (m : Ix → Ix → Field) : Law := ⟨m,0⟩

@[simp] theorem act_plain (T : ℝ) (m : Ix → Ix → Field) (F : Field) (z : Y) :
    (plain m).act T F z = (chartOp m).principal T F z := by
  simp [plain,Law.act,advect]

theorem homogeneous (r : Interior T α D) (v : Morph T α (plain m) (plain n) φ z) (i : Ix) :
    Second T α (φ i) z ∧ (chartOp m).principal T (φ i) z = 0 := by
  have a : prior T α (coord i) (moveTo φ z) :=
    Eventually.of_forall fun _ => coord_second r.frac r.positive i
  have e := v.equation _ a
  rw [act_plain,act_plain,coord_principal] at e
  exact ⟨(v.transfer _ a).self_of_nhds,e⟩

theorem smooth (r : HeatGauge.Classical T α m D) (d : z ∈ D)
    (v : ∀ᶠ y in 𝓝 z, Morph T α (plain m) (plain n) φ y) (i : Ix) :
    ContDiffAt ℝ ∞ (φ i) z := by
  obtain ⟨S,u,o,x⟩ := _root_.mem_nhds_iff.mp ((r.domain.openSet.eventually_mem d).and v)
  have h : S ⊆ D := fun _ l => (u l).1
  have w := restrict_interior r.domain o h
  exact (w.smoothing (q:=chartOp m) (G:=0) (fun y l => r.positive y (h l))
    (fun i j => (r.smooth i j).mono h) (fun _ l => (homogeneous r.domain (u l).2 i).1)
    contDiffOn_const (fun _ l => (homogeneous r.domain (u l).2 i).2)).contDiffAt (o.mem_nhds x)

end Ricci5.Channel
