import Ricci5.KummerCanvasOrbit

/-! # The full source on the open terminal strip with zero extension -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}
variable [FlatShape] {A B : Site} {P Q : FiveManifold} {U F : Tensor}
    {i : ChartIndex} {S : ℝ}

abbrev Path := ℝ → Circle → Stroke

def supply (h : Collar.Fits S) (T : ℝ) (f : Path) (U : Tensor) : Tensor :=
  fun p => if p.1 ∈ Ico 0 T then assemble h (f p.1 p.2.2) U p.1 p.2 else 0

def current (f : Path) (z : Y) := f z.1 (Circle.exp (height z.2))

structure Valid (S T : ℝ) (f : Path) (U : Tensor) : Prop where
  sym : Symmetric U
  turn : ∀ g t, t ∈ Ico 0 T → ∀ x, f t x =
    Mount.turn (parity g) (f t (mirror g x))
  band : ∀ t, t ∈ Ico 0 T → ∀ x, Mark.Band (f t x).value
  ready : ∀ t, t ∈ Ico 0 T → ∃ D, ∀ P : FiveManifold, admissibleAt S D (f t P.2) U t P

namespace Valid
variable {f : Path} (v : Valid S T f U) (h : Collar.Fits S)
include v

theorem symmetric : Symmetric (supply h T f U) := by
  intro g
  funext p
  obtain ⟨t,P⟩ := p
  change ProductAtlas.response g P (Site.base P) (supply h T f U (t,travel g P)) =
    supply h T f U (t,P)
  by_cases k : t ∈ Ico 0 T
  · obtain ⟨D,d⟩ := v.ready t k
    simp only [supply,k,ite_true]
    exact orbit h (v.band t k P.2) (d P) g (d (travel g P)) (v.turn g t k P.2) v.sym
  simp [supply,k]

theorem read (m : Good S A P) (e : t ∈ Ico 0 T) :
    A.pick P (supply h T f U (t,P)) = views S (f t P.2) U t P A := by
  obtain ⟨D,d⟩ := v.ready t e
  simp only [supply,e,ite_true]
  exact compute h (v.band t e P.2) m (d P)

theorem live_at (m : z.2 ∈ BaseMetric.domain S A) (e : z.1 ∈ Ico 0 T) :
    live (A.take (supply h T f U)) z =
      output (plate S A.index) (current f z) (A.take U) z := by
  have a := v.read h m.2 e
  have b : (A.chart.symm z.2).2 = Circle.exp (height z.2) := by rw [A.back]; rfl
  unfold views at a
  rw [b,A.chart.right_inv m.1] at a
  exact a

end Valid

end Ricci5.Canvas
