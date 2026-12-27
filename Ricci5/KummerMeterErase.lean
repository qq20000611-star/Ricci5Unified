import Ricci5.KummerMeterSelect
import Ricci5.KummerInsertOuter
import Ricci5.KummerCaptureLinear

/-! # Scaling and compactness for the projected source -/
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

def cut (a : Stage L) (V : Tensor) := TestZone.erase AxialFamily.fits a.path V

theorem cut_scale (a : Stage L) (V : Tensor) (l : ℝ) :
    cut a (l • V) = l • cut a V := by
  unfold cut TestZone.erase
  rw [smul_sub]
  congr 1
  funext y
  simp only [CapWrite.send,Pi.smul_apply,Capture.read]
  exact map_smul (CapWrite.injection _ _ _) _ _

theorem projected (c : ℝ) (Q : RingAt a) (l : ℝ) (V : Tensor) (j : J) :
    Optics.forcing c Q (l • cut a V) j = Optics.forcing c Q (l • V) j -
      Optics.forcing c Q (CapWrite.send AxialFamily.fits a.path
        (TestZone.read AxialFamily.patch a.path (l • V))) j := by
  rw [←cut_scale,cut,TestZone.erase,Optics.forcing,Optics.forcing,Optics.forcing,
    map_sub,Pi.sub_apply,smul_sub]

theorem tests (h : ∀ A : ∀ i, RingAt (B i), ∀ b : Bool, ∀ z ∈ region b, ∀ j,
    Decays p 1 L.p.α (fun i => Optics.forcing c (A i) (V₀ i) j) z) (v : 0 < M) :
    ∀ᶠ i in p, TestAll c (B i) (V₀ i) M := by
  unfold TestAll
  apply ultra_all
  intro A
  unfold Test
  apply eventually_all.mpr
  intro j
  have d (b : Bool) := compact L.p.holder.pos.le v (Weighted.compact b)
    (Weighted.sub b) (fun z m => h A b z m j)
  filter_upwards [eventually_all.mpr d] with i k
  exact k _

theorem combine {w : Optics.GroupData (L:=L) e p 0} (h : Faint p w.index c η V₀)
    (q : Insert.Small w (Capture.sends w (fun i => (η i)⁻¹ • V₀ i))) (v : 0 < M) :
    ∀ᶠ i in p, TestAll c (w.index i) ((η i)⁻¹ • cut (w.index i) (V₀ i)) M := by
  apply tests _ v
  intro A b z m j
  apply ((h.reader A ⟨Weighted.sub b m,Optics.within m⟩ j).sub
    (Insert.negligible_put q A b z m j)).congr
  filter_upwards with y
  rw [projected]
  rfl

end Ricci5.Meter
