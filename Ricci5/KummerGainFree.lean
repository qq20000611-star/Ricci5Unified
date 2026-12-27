import Ricci5.KummerGainChain

/-! # Smooth division of the full reference error by two axial powers -/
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

def free (K : E → Sheet X) (U : E → Stroke) (A : E → X)
    (a : Frame (Space X) ι) (y z : Space X) (p : E × ℝ) :=
  (bundleAt K U A p).free a y z

def Quiet (K : E → Sheet X) (U : E → Stroke) (A : E → X)
    (a : Frame (Space X) ι) (e : E) :=
  ∀ᶠ t in 𝓝 e, (K t).Sound (U t).value (A t) ∧ Still.Quiet (K t) a (U t).value (A t)

theorem Germ.free_smooth (h : Germ K U A e)
    (a : Frame (Space X) ι) (y z : Space X) (r : ℝ) :
    ContDiffAt ℝ ∞ (free K U A a y z) (e,r) :=
  Input.free_smooth a y z (h.smooth _) (Sheet.Sound.positive_base (u:=(U e).dilate r) h.sound)

theorem vanish (m : (K e).Sound (U e).value (A e))
    (h : Still.Quiet (K e) a (U e).value (A e)) (y z : Space X)
    (v : DifferentiableAt ℝ (free K U A a y z) (e,0)) :
    fderiv ℝ (free K U A a y z) (e,0) (0,1) = 0 := by
  have g := v.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 e).prodMk (hasDerivAt_id' 0))
  exact g.unique (Still.variation_zero m h y z)

variable [FiniteDimensional ℝ E]

theorem reference (m : Germ K U A e) (h : Quiet K U A a e) (y z : Space X) :
    ∀ᶠ p in 𝓝 (e,(0:ℝ)),
      free K U A a y z p = p.2^2 * Division.twice (free K U A a y z) p := by
  have g := m.free_smooth a y z 0
  refine Division.second g ?_ ?_
  · filter_upwards [h] with t l
    simp only [free,bundleAt,phase,Still.dilate_zero,l.2.static]
  have k : ContinuousAt (fun t : E => (t,(0:ℝ))) e :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [h,k.tendsto.eventually
    ((g.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞))).eventually (by simp))] with t l d
  exact vanish l.1 l.2 _ _ (d.differentiableAt one_ne_zero)

end Ricci5.Gain
