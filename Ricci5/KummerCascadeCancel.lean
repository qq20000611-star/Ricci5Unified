import Ricci5.KummerCascadeProjection

/-! # Exact cancellation of the feedback and the removed cap projection -/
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

theorem phase_zero (d : L.PhaseEquation l X X 0
    (L.completeForce (project L l X U F))) (m : u ∈ L.domain) :
    correction L l X U F 0 (u.1-L.b) (Circle.exp u.2) = 0 := by
  funext i
  have h := congrFun (Assembly.solve d (Setup.mem m)) i
  change _ = L.extend (project L l X U F i) u at h
  rw [L.extend_eq _ m,project] at h
  exact (add_left_cancel (show Assembly.diffusion L.slab 0 u (L.field l X) i + _ =
    Assembly.diffusion L.slab 0 u (L.field l X) i + 0 from h.symm.trans (add_zero _).symm))

theorem vanish (q : Prepared L l) (s : X ∈ L.ball l)
    (k : ProductAtlas.Symmetric U) (h : ProductAtlas.Symmetric F)
    (d : L.PhaseEquation l X X 0 (L.completeForce (project L l X U F)))
    (m : t ∈ Ico 0 (duration L)) (b : Tip) (y : Circle) :
    correction L l X U F b t y = 0 := by
  have i : (L.b+t,(y:ℂ).arg) ∈ L.domain :=
    ⟨le_add_of_nonneg_right m.1,(lt_sub_iff_add_lt'.mp m.2)⟩
  have e := phase_zero d i
  rw [common q s k h m]
  simpa only [add_sub_cancel_left,Circle.exp_arg] using e

def Equation (L : Setup) (l : ℝ) (X : Setup.Triple) (U F : Tensor) :=
  ∀ t ∈ Ioo (duration L/2) (duration L), ∀ A : Site, ∀ P ∈ A.chart.source,
    ProductAtlas.action (Frozen.model fits (raw L l X t P.2)) U A (duration L) t
      (A.chart P) = A.pick P (F (t,P))

theorem cancel (q : Prepared L l) (s : X ∈ L.ball l)
    (k : ProductAtlas.Symmetric U) (h : ProductAtlas.Symmetric F)
    (d : L.PhaseEquation l X X 0 (L.completeForce (project L l X U F)))
    (w : Matches L l X F U (duration L)) : Equation L l X U F := by
  intro t m A P g
  have e (b : Tip) : -feedback L l X U b t P.2 = TestZone.read patch (raw L l X) F b t P.2 :=
    (eq_neg_of_add_eq_zero_left (vanish q s k h d ⟨(late m).1.le,m.2⟩ b P.2)).symm
  have u := w _ m A P g
  simp only [left,WaveFront.right,TestZone.erase,Pi.sub_apply,CapWrite.send,e] at u
  exact (A.pick P).symm_apply_eq.mp (sub_left_inj.mp u)

end Ricci5.Cascade
