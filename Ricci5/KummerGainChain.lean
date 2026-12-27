import Ricci5.KummerStillJet
import Ricci5.KummerDivisionQuadratic

/-! # Stability of parametrized phase sheets under smooth parameter choices -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Gain

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {E D X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {K : E → Sheet X} {U : E → Stroke} {A : E → X}
  {e : E} {d : D} {b : Spin} {x : X}
  {ι : Type} [Fintype ι] {a : Frame (Space X) ι} {y z : Space X}

omit [FiniteDimensional ℝ X] in
theorem change (h : Sheet.Moving K e b x) {g : D → E} (m : ContDiffAt ℝ ∞ g d)
    (r : g d = e) : Sheet.Moving (fun q => K (g q)) d b x := by
  subst e
  let f := fun p : D × Spin × X => (g p.1,p.2)
  have u : ContDiffAt ℝ ∞ f (d,b,x) := (m.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have l := h.metric.comp (f:=f) (d,b,x) u
  have k := h.lift.comp (f:=f) (d,b,x) u
  exact ⟨l,k⟩

omit [FiniteDimensional ℝ X] in
theorem regular (h : Sheet.Moving K e b x) : (K e).Regular b x :=
  ⟨h.metric.comp (f:=fun p => (e,p)) _ (contDiffAt_const.prodMk contDiffAt_id),
    h.lift.comp (f:=fun p => (e,p)) _ (contDiffAt_const.prodMk contDiffAt_id)⟩

def phase (U : E → Stroke) (p : E × ℝ) := (U p.1).dilate p.2

theorem smooth_phase (m : ContDiffAt ℝ ∞ U e) (r : ℝ) :
    ContDiffAt ℝ ∞ (phase U) (e,r) := by
  have l := m.comp (e,r) contDiffAt_fst
  exact l.fst.prodMk ((contDiffAt_snd.smul l.snd.fst).prodMk
    (((contDiffAt_snd.pow 2).smul l.snd.snd.fst).prodMk
      ((contDiffAt_snd.pow 2).smul l.snd.snd.snd)))

def bundleAt (K : E → Sheet X) (U : E → Stroke) (A : E → X) (p : E × ℝ) :=
  (K p.1).input (phase U p) (A p.1)

structure Germ (K : E → Sheet X) (U : E → Stroke) (A : E → X) (e : E) : Prop where
  family : Sheet.Moving K e (U e).value (A e)
  stroke : ContDiffAt ℝ ∞ U e
  place : ContDiffAt ℝ ∞ A e
  sound : (K e).Sound (U e).value (A e)

theorem Germ.smooth (h : Germ K U A e) (r : ℝ) :
    ContDiffAt ℝ ∞ (bundleAt K U A) (e,r) := by
  exact Sheet.Moving.input_smooth (e:=(e,r)) (K:=fun p : E × ℝ => K p.1)
    (U:=phase U) (P:=fun p => A p.1)
    (change (d:=(e,r)) h.family contDiffAt_fst rfl) (smooth_phase h.stroke r) (h.place.comp (e,r) contDiffAt_fst)

end Ricci5.Gain
