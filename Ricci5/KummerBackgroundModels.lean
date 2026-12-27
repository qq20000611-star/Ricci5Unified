import Ricci5.KummerBackgroundCone
import Ricci5.KummerBackgroundEnds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The full model convergence hypothesis for the family of Kummer
backgrounds. All three metric representations are supplied by the
construction, so one need only state the actual differential equations. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}

open Annular

theorem three_limits (Q : ℕ → BackgroundScale) (h : Shrinking (geometry ∘ Q)) :
    ThreeLimits (geometry ∘ Q) (fun _ => 1) (fun _ => 1) 1 := by
  refine ⟨fun _ => one_pos,fun _ => one_pos,one_pos,cap_limit (P:=Q) h.ratio,
    exterior_limit Q,?_⟩
  intro b φ _ r _ rp ht
  exact cone_limit (Q ∘ φ) b rp ht

theorem models : CompactModels (range geometry) := by
  intro D mem h
  choose Q hQ using mem
  have eq : D = geometry ∘ Q := funext fun n => (hQ n).symm
  subst D
  exact ⟨id,strictMono_id,_,_,_,three_limits Q h⟩

structure Equation (P : BackgroundScale) (u f : OneForm) : Prop where
  cap : ∀ b i (q : affineDomain),
    roughOne (CapBlowup.background P) (CapBlowup.original u b i) (coord q.val) =
      CapBlowup.original f b i (coord q.val)
  cone : ∀ b x, x ≠ 0 → Hopf.mass x < coreRadius^2 →
    roughOne (annulus P) (lifted u b) x = lifted f b x
  outer : ∀ (x : E) (h : quotientPoint (wrap x)∈regular),
    windowParam (wrap x) (center (wrap x) h) ∈ exterior P.S →
    roughOne (FlatCone.flatMetric 1) (onCover u) x = onCover f x

theorem Equation.physical {u f : OneForm} (h : Equation P u f) :
    Equations (geometry P) u f := by
  refine ⟨⟨cap_represents P,h.cap⟩,⟨cone_represents P,h.cone⟩,⟨?_,h.outer⟩⟩
  intro x hx hy
  have m := outer_represents P (wrap x) (center (wrap x) hx) hy
  change Represents P.energy _ (FlatCone.flatMetric 1 x)
  simpa only [FlatCone.flatMetric,one_smul] using! m

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
