import Ricci5.KummerCascadeCancel
import Ricci5.KummerCascadeDetect
import Ricci5.KummerCascadeParity
import Ricci5.KummerCascadeForce

/-! # Simultaneous solution on the open time strip and exact removal of all projectors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cascade

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open WaveFront (left right Matches late)
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

variable {B δ s C : ℝ} {n : ℕ} {e : 0 ≤ c+1}
open Kummer.Terminal
variable {N : Box L c l M B → Tensor} {j₀ : Box L c l M B} {u : Point} {b : Tip}

structure Estimate (L : Setup) (e : 0 ≤ c+1) (l M B s δ C : ℝ)
    (N : Box L c l M B → Tensor) : Prop extends Source L c l M B N where
  weighted : ∀ j, WaveFront.Controlled L e l s (M*δ) (phase j) (N j)
  cap : ∀ j i, L.CapBound l (phase j) (force N j i) C

theorem fixed {ε : ℝ} (h : L.Admits B ε) (a : B ∈ Ioc (0:ℝ) L.width)
    (q : Prepared L l) (i : Convey.Inverse L n e s δ) (b : l < s) (m : 0 < M)
    (d : Estimate L e l M B s δ C N)
    (small : ∀ E ∈ L.ball l, ∀ f : Fn, L.Symmetric f → L.CapBound l E f C →
      Drift.ForcingBound L.slab L.pattern (L.extend f) (ε*l^2)) :
    ∃ j : Box L c l M B, Equation L l (phase j) (state j) (N j) ∧
      L.PhaseEquation l (phase j) (phase j) 0 (L.completeForce (force N j)) := by
  obtain ⟨j,u,v⟩ := Loop.coupled h a (Pond.compact q c M) (Pond.convex L c l M)
    (WaveFront.nonempty L c l m.le)
    (P:=fun j W => Matches L l (phase j) (N j) W (duration L)) (d.detect q a.2)
    (fun j => WaveFront.solve q i b m (ball a.2 j) (d.symmetric j) (d.weighted j))
    (F:=force N) small (d.parity q a.2) d.cap (d.force_cont q a.2)
  exact ⟨j,cancel q (ball a.2 j) (Pond.symm j.property.1) (d.symmetric j) v u,v⟩

end Ricci5.Cascade
