import Ricci5.KummerReadingShell
import Ricci5.KummerOuterInjective

/-! # Every truncated family admits exterior tests -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

open Microscope
open Horizon (State packet fieldJet frozen)
open Tracking (Track)
namespace Probe
variable (q : Probe a)
variable {B : ℕ → Stage L} {Q : ∀ i, Probe (B i)}

open Kummer.CanonicalForm Kummer.CapMetric
open Outside (Above)
open ALE (Spin)
open BaseMetric (lateral)
variable {o : Spin} {η τ : ℝ} {w : C2} {q₀ : ℕ → C2}

theorem radial (w : C2) (r : ℝ) (d : Real.sqrt (flatNorm w) ≤ coreRadius) :
    ρ (flat (w,r)) = Real.sqrt (flatNorm w) := by
  rw [← Outside.norm w r,Real.sqrt_sq (norm_nonneg _),Outer.off_norm] at d ⊢
  exact physical.chart _ (d.trans Outer.core_injective)

instance (a : Stage L) : Nonempty (Probe a) := by
  let w : C2 := ((coreRadius:ℂ),0)
  have h : Real.sqrt (flatNorm w) = coreRadius := by
    simp [w,flatNorm,Complex.normSq_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_of_pos coreRadius_pos]
  have e := (radial w 0 h.le).trans h
  refine ⟨⟨0,flat (w,0),e.symm ▸ coreRadius_pos,⟨le_rfl,a.cut.pos.le⟩,?_⟩⟩
  rw [e]
  have j := a.aperture 0 (project (flat (w,0))).2
  unfold AxialFamily.patch at j
  unfold Stage.path
  nlinarith [core_le_one,coreRadius_pos]

end Probe

end Ricci5.Reading
