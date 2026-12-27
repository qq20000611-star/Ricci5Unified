import Ricci5.KummerMeterErase
import Ricci5.KummerMeterSupply

/-! # Small projected sources and small moments with the original data recovered -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meter

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
variable {V₀ : ℕ → Tensor} {η : ℕ → ℝ} {e : 0 ≤ c+1}
open Weighted (region)

theorem measures (e : 0 ≤ c+1) (h : TestAll c a V M) :
    (CapLens.scope e a).measures V M := fun k j => h (CapLens.choose a k) j

theorem Faint.present (w : Optics.GroupData (L:=L) e p 0) (h : Faint p w.index c η V₀)
    (f : ∀ᶠ i in p, ProductAtlas.Forcing (w.index i).T L.p.α (V₀ i)) :
    Insert.Small w (Capture.sends w (fun i => (η i)⁻¹ • V₀ i)) := by
  obtain ⟨κ,d,b⟩ := h.select w.small
  have g : ∀ᶠ i in p, 0 < κ i ∧
      (CapLens.scope e (w.index i)).measures ((κ i)⁻¹ • (η i)⁻¹ • V₀ i) (κ i) := by
    filter_upwards [b] with i t
    rw [smul_smul,←mul_inv]
    exact ⟨t.1,measures e t.2⟩
  obtain ⟨q⟩ := record (V:=fun i => (η i)⁻¹ • V₀ i) d g
  exact reads w q (f.mono fun _ m => normal m _)

variable (run : Parcel.Run L c p)
theorem cap (k : L.p.m = 1000) (u : 1300 ≤ c) (d : c+1 ≤ 2996) :
    Insert.Small (raised run).archive (Capture.sends (raised run).archive
      (fun i => (Strong.allowance (run.index i).l)⁻¹ • run.change i)) :=
  Faint.present (raised run).archive (difference run k u d) (variation run)

theorem controlled (k : L.p.m = 1000) (d : c+1 ≤ 2996) (v : 0 < M) :
    ∀ᶠ i in p, (CapLens.scope run.exponent (run.index i)).data
      (cut (run.index i) (run.force i)) (run.error i*M) := by
  have q := Faint.present run.archive (small run k d) (regular run)
  have h := combine (w:=run.archive) (small run k d) q v
  filter_upwards [h,regular run] with i b g
  have a : (CapLens.scope run.exponent (run.index i)).data
      ((run.error i)⁻¹ • cut (run.index i) (run.force i)) M :=
    ⟨((run.index i).erased g).scale _,measures _ b⟩
  have y := Stage.Scope.scale _ a _ (run.pos i)
  rw [smul_inv_smul₀ (run.pos i).ne'] at y
  exact y

end Ricci5.Meter
