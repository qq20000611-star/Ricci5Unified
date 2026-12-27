import Ricci5.KummerPencilExpansion
import Ricci5.KummerPencilSound

/-! # Smoothness of the reference and perturbed inverse as functions of normalized chart data -/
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
variable {G : Input X}
variable {J : E → Input X} {V R : E → Jet (Space X)} {e : E}
    {n : WithTop ℕ∞}
namespace Input

theorem smooth_ref (g : ContDiffAt ℝ n J e) (d : Positive (J e).base.val) :
    ContDiffAt ℝ n (fun p => (J p).ref) e :=
  (d.dual.smooth n).comp e (f:=fun p => (J p).base.val) g.fst.fst

theorem smooth_inv (g : ContDiffAt ℝ n J e) (v : ContDiffAt ℝ n V e)
    (d : Positive ((J e).base+V e).val) :
    ContDiffAt ℝ n (fun p => (J p).inv (V p)) e :=
  (d.dual.smooth n).comp e (f:=fun p => ((J p).base+V p).val) (g.fst.add v).fst

theorem smooth_moving (g : ContDiffAt ℝ n J e) (d : Positive (J e).base.val) :
    ContDiffAt ℝ n (fun p => (J p).moving) e := by
  have l := g.snd.snd.snd.snd
  exact g.snd.snd.fst.prodMk (g.fst.prodMk ((smooth_ref g d).prodMk
    (contDiffAt_const.prodMk (l.fst.prodMk (l.snd.fst.prodMk
      (l.snd.snd.prodMk contDiffAt_const))))))

theorem smooth_rest (g : ContDiffAt ℝ n J e) (d : Positive (J e).base.val) :
    ContDiffAt ℝ n (fun p => (J p).rest) e :=
  contDiffAt_const.prodMk (g.snd.fst.prodMk ((smooth_ref g d).prodMk contDiffAt_const))

theorem smooth_params (g : ContDiffAt ℝ n J e) (v : ContDiffAt ℝ n V e)
    (d : Positive (J e).base.val) (b : Positive ((J e).base+V e).val) :
    ContDiffAt ℝ n (fun p => (J p).moving.parameters (V p) ((J p).inv (V p))) e :=
  (smooth_moving g d).prodMk ((g.fst.add v).fst.prodMk (smooth_inv g v b))

end Input

end Ricci5.Pencil
