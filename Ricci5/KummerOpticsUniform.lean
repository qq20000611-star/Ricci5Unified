import Ricci5.KummerRescalingMeasured
import Ricci5.KummerRescalingProbe

/-! # Uniform control on an enlarged region with no extra regularity assumptions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

variable (w : GroupData (L:=L) e p n) (a₀ : ∀ i, RingAt (w.index i))

theorem all_readings (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) (b : Bool) (j : J) :
    Good p 1 L.p.α z b (values w a₀ b j) := by
  rcases alternatives p a₀ with ⟨P,u⟩|⟨C,u⟩
  · apply (Rescaling.outer_good (W₀:=w) P h d b j).congr
    filter_upwards [joint_fst.eventually u] with y e
    rw [values,values,e]
  apply (Rescaling.core_good (W₀:=w) C h d b j).congr
  filter_upwards [joint_fst.eventually u] with y e
  rw [values,values,e]

theorem uniform (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) (j : J) :
    JetBound p 1 L.p.α (Weighted.Sample.read (sample w a₀) j) z := by
  have a := all_readings w a₀ h d false j
  apply JetBound.congr a
  filter_upwards with y
  change 1 * _ = _
  exact one_mul _

theorem homogeneous (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) (j : J) :
    Decays p 1 L.p.α (load w a₀ w.F j) z :=
  all_readings w a₀ h d true j

theorem bounds (b : Bool) : bounded w a₀ b :=
  fun _ m j => (uniform w a₀ (Weighted.sub b m) (within m).le j).envelope

theorem datum (b : Bool) : negligible w a₀ b w.F :=
  fun _ m j => homogeneous w a₀ (Weighted.sub b m) (within m).le j

theorem sample_limit (w₁ : Batch (L:=L) e p n) (A₁ : ∀ i, RingAt (w₁.index i)) (h : ∀ᶠ i in p, (sample w₁.toArchive A₁ i).initial = b)
    (u : negligible w₁.toArchive A₁ b (pulse w₁.toArchive)) (v : negligible w₁.toArchive A₁ b (feedback w₁.toArchive)) :
    ∃ Q, Weighted.Sample.Limits p L.p.α (sample w₁.toArchive A₁) b Q :=
  limits w₁ A₁ h (bounds w₁.toArchive A₁ b) (datum w₁.toArchive A₁ b) u v

end Ricci5.Optics
