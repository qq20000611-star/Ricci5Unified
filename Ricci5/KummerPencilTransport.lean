import Ricci5.KummerPencilMoving

/-! # Smooth families of shear jets, material drifts and the spatial input -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}

namespace Sheet

variable {K : E → Sheet X} {U : E → Stroke} {P : E → X} {e : E}

namespace Moving
variable (w : Moving K e (U e).value (P e)) (d : ContDiffAt ℝ ∞ U e)
    (l : ContDiffAt ℝ ∞ P e)
include w d l

omit [FiniteDimensional ℝ X] l in
theorem horizontal_smooth :
    ContDiffAt ℝ ∞ (fun p : E × Space X => (K p.1).horizontal (U p.1) p.2) (e,0,P e) := by
  have c : ContDiffAt ℝ ∞ (fun p : E × Space X => U p.1) (e,0,P e) :=
    d.comp _ contDiffAt_fst
  exact ((w.shifts d).clm_apply (c.snd.fst.add
    (contDiffAt_snd.fst.smul c.snd.snd.fst))).neg

omit [FiniteDimensional ℝ X] in
theorem shear_smooth : ContDiffAt ℝ ∞ (fun p => (K p).shear (U p) (P p)) e := by
  let G := fun p => (K p).horizontal (U p)
  have h := w.horizontal_smooth d
  have j := partial_regular (G:=G) (q:=(e,0,P e)) h
  have k := partial_regular (G:=fun p => fderiv ℝ (G p)) (q:=(e,0,P e)) j
  exact (h.prodMk (j.prodMk k)).comp e (f:=fun p => (p,0,P p))
    (contDiffAt_id.prodMk (contDiffAt_const.prodMk l))

omit [FiniteDimensional ℝ X] in
theorem velocity : ContDiffAt ℝ ∞
    (fun p => ((K p).advect (U p) (P p),(K p).slope (U p) (P p))) e := by
  have c : ContDiffAt ℝ ∞ (fun p : E × Space X => U p.1) (e,0,P e) :=
    d.comp _ contDiffAt_fst
  let G := fun p => (K p).generator (U p)
  have h : ContDiffAt ℝ ∞ (Function.uncurry G) (e,0,P e) :=
    ((w.shifts d).clm_apply c.snd.snd.snd).neg
  have j := partial_regular (G:=G) (q:=(e,0,P e)) h
  exact (h.prodMk j).comp e (f:=fun p => (p,0,P p))
    (contDiffAt_id.prodMk (contDiffAt_const.prodMk l))

omit [FiniteDimensional ℝ X] in
theorem twist_smooth : ContDiffAt ℝ ∞ (fun p => (K p).twist (U p) (P p)) e := by
  have a := (slots (G:=fun p => (K p).lift) w.lift d l).dt
  have h := w.shear_smooth d l
  have c := w.velocity d l
  have m := (a.clm_apply d.snd.fst).neg
  exact ((m.sub (c.snd.clm_apply contDiffAt_const)).add
    (c.snd.clm_apply (up.contDiff.contDiffAt.comp e h.fst))).sub
      (h.snd.fst.clm_apply (up.contDiff.contDiffAt.comp e c.fst))

theorem input_smooth : ContDiffAt ℝ ∞ (fun p => (K p).input (U p) (P p)) e :=
  (w.jet d l).prodMk ((w.still d l).prodMk ((w.shear_smooth d l).prodMk
    ((w.products d l).dt.prodMk ((w.twist_smooth d l).prodMk (w.velocity d l)))))

end Moving

end Sheet

end Ricci5.Pencil
