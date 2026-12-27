import Ricci5.KummerGainFree

/-! # The correction linearization gains one power and the quadratic error stays smooth -/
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

variable {V : E → Jet (Space X)} {r : ℝ}

def linear (K : E → Sheet X) (U : E → Stroke) (A : E → X)
    (V : E → Jet (Space X)) (a : Frame (Space X) ι) (y z : Space X) (p : E × ℝ) :=
  (bundleAt K U A p).linear a (V p.1) y z

def high (K : E → Sheet X) (U : E → Stroke) (A : E → X)
    (V : E → Jet (Space X)) (a : Frame (Space X) ι) (y z : Space X)
    (p : (E × ℝ) × ℝ) :=
  (bundleAt K U A p.1).high a (V p.1.1) y z (p.2 • V p.1.1)

theorem Germ.linear_smooth (h : Germ K U A e) (k : ContDiffAt ℝ ∞ V e)
    (a : Frame (Space X) ι) (y z : Space X) (r : ℝ) :
    ContDiffAt ℝ ∞ (linear K U A V a y z) (e,r) :=
  Input.linear_smooth (J:=bundleAt K U A) (e:=(e,r)) (V:=fun p : E × ℝ => V p.1) a y z (h.smooth r)
    (Sheet.Sound.positive_base (u:=(U e).dilate r) h.sound) (k.comp (f:=Prod.fst) (e,r) contDiffAt_fst)

theorem Germ.high_smooth (h : Germ K U A e) (k : ContDiffAt ℝ ∞ V e)
    (a : Frame (Space X) ι) (y z : Space X) (r : ℝ) :
    ContDiffAt ℝ ∞ (high K U A V a y z) ((e,r),0) := by
  let v := fun p : (E × ℝ) × ℝ => V p.1.1
  have l : ContDiffAt ℝ ∞ v ((e,r),0) := k.comp _ contDiffAt_fst.fst
  have d := Sheet.Sound.positive_base (u:=(U e).dilate r) h.sound
  have g := (h.smooth r).comp ((e,r),(0:ℝ)) contDiffAt_fst
  exact Input.high_smooth (J:=fun p => bundleAt K U A p.1) (R:=v) (V:=fun p => p.2 • v p)
    a y z g d (contDiffAt_snd.smul l) (by rw [zero_smul,add_zero]; exact d) l

theorem correction (h : Germ K U A e) (k : ContDiffAt ℝ ∞ V e)
    (a : Frame (Space X) ι) (y z : Space X) :
    ∀ᶠ p in 𝓝 (e,(0:ℝ)), linear K U A V a y z p =
      p.2 * Division.split (linear K U A V a y z) p := by
  refine Division.first (h.linear_smooth k a y z _) (Eventually.of_forall fun t => ?_)
  simp [linear,bundleAt,phase,Still.linear]

end Ricci5.Gain
