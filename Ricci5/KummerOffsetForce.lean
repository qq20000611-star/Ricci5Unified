import Ricci5.KummerOffsetSign

/-! # Eliminating the full background diffusion from the nonlinear phase map -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Offset

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration)
open Panel (Stage)
open Pencil (Stroke)
open MomentFlow (axis raw)
open Kummer.Terminal (Slot)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t r u c M l : ℝ} {s : Slot} {L : Setup}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
variable [FlatShape] {U V : Tensor} {B : ℝ} {P : FiveManifold} {A : Site}
    {a : Stage L} {j : Cascade.Universe L c l M} {b : Tip} {o : ℝ} {q : C2}
open Cascade (Universe phase state ball)
open Kummer.Residual (Form Space Jet up)
open EguchiHanson (Space4 Mat4)
open Rhythm (line source residual Safe)

open Kummer.Terminal (Point)

def delta (L : Setup) (l : ℝ) (X : Setup.Triple) (U : Tensor) :=
  source L l X U - source L l X 0

theorem balance (v : Pond.Prepared L l) (e : Safe L c l M) (k : 0 ≤ M)
    (h : X ∈ L.ball l) (w : U ∈ Pond.states L c l M) (i : Fin 3)
    {p₀ : Point} (m : p₀ ∈ L.domain) :
    Cascade.project L l X U (source L l X U) i p₀ =
      Cascade.correction L l X U (delta L l X U) 0 (p₀.1-L.b) (Circle.exp p₀.2) i := by
  have r := Cascade.start m
  obtain ⟨a,hl,hx,f⟩ := MomentFlow.selected v h r.2
  subst l X
  have g : p₀.1-L.b ∈ Icc 0 a.T := ⟨r.1,f.le⟩
  have d := diffusion g v e k 0 p₀.2
  rw [add_sub_cancel,Prod.mk.eta] at d
  rw [Cascade.project,Cascade.correction,Cascade.correction,delta,subtract g
    (Rhythm.local_source v e a rfl h w) (Rhythm.local_source v e a rfl h (zero _ _ _ k)),d]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
  ring

theorem force (v : Pond.Prepared L l) (e : Safe L c l M) (k : 0 ≤ M)
    (j : Universe L c l M) (i : Fin 3) {p₀ : Point} (m : p₀ ∈ L.domain) :
    Cascade.force residual j i p₀ =
      Cascade.correction L l (phase j) (state j) (delta L l (phase j) (state j))
        0 (p₀.1-L.b) (Circle.exp p₀.2) i := balance v e k (ball le_rfl j) j.property.1 i m

end Ricci5.Offset
