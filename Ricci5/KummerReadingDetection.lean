import Ricci5.KummerReadingExterior

/-! # Rigidity and vanishing of all finite tuning coefficients from coverage alone -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f : I → Field}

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

variable (w : Series X p n) (g : ∀ a, Includes (X a) c)

open Panel.Stage.Series
variable {b : Bool}

include g

theorem global (h : Scene L c n) (j : J) :
    Puncture.Global p L.p.α h (parity_sq (odd j)) (fun i => w.coeff i j) (w.exterior j) :=
  w.global h (cover w g (by linarith [h.low,Nat.cast_nonneg (α:=ℝ) n])) j

theorem cost_limit (h : Scene L c n) : Tendsto w.coeff p (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact (Puncture.Global.zero L.p.holder (global w g h j)).1

theorem detect (h : Scene L c n) (j : J) {d : ℕ → Y} (u : Tendsto d p (𝓝 z))
    (m : z ∈ Puncture.exterior physical (duration L)) :
    Comparison p L.p.α (fun i => w.exterior j i (d i)) :=
  .exterior (global w g h j) u m

omit g

theorem sufficient (h : Scene L c n) (r : ∀ a, Includes (X a) c)
    (q : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
      ∀ v : Stage.Seq X p n, ∀ x : ℕ → K, ∀ b,
      (∀ᶠ i in p, (Test.track v.tests x i).initial = b) →
      (∃ Q, Sample.Limits p L.p.α (Test.track v.tests x) b Q) ∧
        Visible p L.p.α (Test.track v.tests x) b) :
    Models (Stage.family X n) h := by
  refine ⟨?_,q⟩
  intro p _ v j
  exact ⟨_,global (Stage.Seq.series v) r h j⟩

end Ricci5.Reading
