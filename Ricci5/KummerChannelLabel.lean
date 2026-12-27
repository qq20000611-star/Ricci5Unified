import Ricci5.KummerChannelAtlas

/-! # Identification with the original smooth structure needs only C¹ spatial raw charts -/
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

variable {r : RawAtlas X T α U₀}
open scoped Manifold

variable [ChartedSpace Space5 X]

structure Marked (r : RawAtlas X T α U₀) (s : ℝ) : Prop where
  forward : ∀ A ∈ r.patches, ∀ p, (s,p) ∈ A.map.source →
    ContDiffAt ℝ 1 (fun x => (A.map (s,(chartAt Space5 p).symm x)).2) (chartAt Space5 p p)
  inverse : ∀ A ∈ r.patches, ∀ p, (s,p) ∈ A.map.source →
    ContDiffAt ℝ 1 (fun x => chartAt Space5 p (A.map.symm (s,x)).2) (A.map (s,p)).2

def Marked.label (m : Marked r s) : World.Label r.atlas s X where
  identify := Homeomorph.refl _
  forward := by
    rintro _ ⟨A,j,d,rfl⟩ p h
    let c := chartAt Space5 p
    have u : ContDiffAt ℝ 1 (fun x => A.map (s,c.symm x)) (c p) := by
      have e : (fun x => A.map (s,c.symm x)) =
          (fun x => (s,(A.map (s,c.symm x)).2)) := by
        funext x; exact Prod.ext (A.fst _) rfl
      rw [e]
      exact contDiffAt_const.prodMk (m.forward A j p h.1)
    have n : A.map (s,c.symm (c p)) ∈ d.S := by
      rw [c.left_inv (mem_chart_source Space5 p)]; exact h.2
    exact HeatGauge.eu.symm.contDiff.contDiffAt.comp _
      (((d.sheet.move n).c.comp (f:=fun x => A.map (s,c.symm x)) _ u).snd)
  reverse := by
    rintro _ ⟨A,j,d,rfl⟩ p h
    let c := A.code d (s,p)
    have v : (s,c) ∈ A.rangeSet d := (A.tile d).maps h
    have q : moveTo d.ψ (pack (s,c)) = A.map (s,p) := by
      rw [show pack (s,c) = _ from A.code_eq d (s,p)]
      exact d.sheet.left h.2
    have e := m.inverse A j p h.1
    rw [←q] at e
    have f : ContDiffAt ℝ 1 (fun x => pack (s,x)) c :=
      (pack_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _
        (contDiffAt_const.prodMk contDiffAt_id)
    exact e.comp (f:=fun x => (moveTo d.ψ (pack (s,x))).2)
      (g:=fun y => chartAt Space5 p (A.map.symm (s,y)).2) c (((d.sheet.back v).c.comp (f:=fun x => pack (s,x)) c f).snd)

end Ricci5.Channel
