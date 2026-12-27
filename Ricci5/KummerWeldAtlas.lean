import Ricci5.KummerWeldOverlap
import Ricci5.KummerChannelLabel
import Ricci5.KummerProductAtlasMark

/-! # The raw atlas associated to an actual nonlinear solution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Pencil.Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Epoch (stop region line perturb law chart)
open Balance (co components traceConn)
open Channel (Law)
variable {B : Site} {v : Room} {C : Change Room} {D₀ D₁ : Law} {y₀ : Y}

variable (s₀ : Solution L l)

def place (A : Site) : Channel.Patch FiveManifold where
  map := (OpenPartialHomeomorph.ofSet (Ioo 0 (stop L)) isOpen_Ioo).prod
    (A.chart.restrOpen {p | Good patch A p} (Good.openSet patch A))
  fst := fun _ => rfl
  fst' := fun _ => rfl
  law := law s₀ A

theorem source (A : Site) (t : ℝ) (P : FiveManifold) :
    (t,P) ∈ (place s₀ A).map.source ↔ t ∈ Ioo 0 (stop L) ∧ Good patch A P :=
  ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,e.2.1,e.2⟩⟩

theorem target (A : Site) : (place s₀ A).map.target = region L A := rfl

theorem compatibility (m : z ∈ (place s₀ A).map.target)
    (n : (place s₀ A).map.symm z ∈ (place s₀ B).map.source) :
    Channel.Morph (stop L) L.p.α (place s₀ A).law (place s₀ B).law
      ((place s₀ A).change (place s₀ B)) z := by
  have k := overlap s₀ (P:=A.chart.symm z.2) (A:=A) (B:=B) (t:=z.1) m.1 m.2.2 n.2.2
  rw [A.chart.right_inv m.2.1] at k
  exact k

def atlas : Channel.RawAtlas FiveManifold (stop L) L.p.α (Ioo 0 (stop L)) where
  patches := range (place s₀)
  cover := by
    intro w m
    obtain ⟨A,d⟩ := BaseMetric.exists_good fits w.2
    exact ⟨_,⟨A,rfl⟩,(source s₀ A _ _).mpr ⟨m,d⟩⟩
  solve := by
    rintro _ ⟨A,rfl⟩
    exact Epoch.solved s₀ A
  compatibility := by
    rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ _ m n
    exact compatibility s₀ m n

theorem marked (s : ℝ) : Channel.Marked (atlas s₀) s := by
  constructor
  · rintro _ ⟨A,rfl⟩ p h
    have c := Site.forward (a:=A) (p:=p) h.2.1
    exact (eu.contDiff.contDiffAt.comp _ c).of_le (by simp)
  rintro _ ⟨A,rfl⟩ p h
  have c := Site.inverse (a:=A) (p:=p) h.2.1
  exact (c.comp (A.chart p) (f:=eu.symm) eu.symm.contDiff.contDiffAt).of_le (by simp)

end Ricci5.Weld
