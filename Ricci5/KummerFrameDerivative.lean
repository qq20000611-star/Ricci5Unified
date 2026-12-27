import Ricci5.KummerPatchDescent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compatibility of local rows is preserved by differentiating the
parameter. The linear comparison map is fixed by the reference atlas,
and the derivative is only needed at the two points being compared. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν δ : ℝ}

theorem frame_deriv {b : ℝ} {F G : ℝ → PatchRows} (hd : 0 < δ)
    (hf : ∀ᶠ c in 𝓝 b, FrameLaw P p ν δ (F c))
    (d : ∀ y, ∀ x ∈ ball (p y).center δ, ∀ j, HasDerivAt (fun c => F c y x j) (G b y x j) b) :
    FrameLaw P p ν δ (G b) := by
  intro y x hx z T hT
  have atRow (r : Resolved) (u : E) (hu : u ∈ ball (p r).center δ) :
      HasDerivAt (fun c => F c r u) (G b r u) b :=
    hasDerivAt_pi.mpr (d r u hu)
  have atCenter := atRow z _ (mem_ball_self hd)
  have db := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt b atCenter
  exact (atRow y x hx).unique (db.congr_of_eventuallyEq (hf.mono fun _ h => h y x hx z T hT))

theorem frame_deriv_all {F : ℕ → ℝ → PatchRows} (hd : 0 < δ)
    (hf : ∀ b ∈ ball (1:ℝ) (1/2), FrameLaw P p ν δ (F 0 b))
    (d : ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ, ∀ j,
      HasDerivAt (fun c => F n c y x j) (F (n+1) b y x j) b) :
    ∀ n, ∀ b ∈ ball (1:ℝ) (1/2), FrameLaw P p ν δ (F n b) := by
  intro n
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro b hb
    exact frame_deriv (F:=F n) (G:=F (n+1)) hd
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hb) ih) (d n b hb)

end Ricci5.Kummer.RealGeometry
