import Ricci5.KummerWeldInvariant

/-! # Spacetime maps induced by static spatial transitions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp Frame up Shift Change Dual christ)
open Canvas (Room frame)
open Channel (Law)
open AtlasHeat Parametrix
open HeatJet (Row)
variable {T α : ℝ} {G N : State} {a b : Law} {z w : Y} {c : Change Room}
    {φ ψ : Ix → Field} {i j : Ix}

open BaseMetric (placed height lateral)
open Canvas (point)
open Upgrade (slide)
def coords (f : E → E) (i : Ix) (z : Y) := f z.2 i

@[simp] theorem move (f : E → E) (z : Y) :
    HeatChange.moveTo (coords f) z = (z.1,f z.2) := by
  apply Prod.ext rfl
  ext i
  rfl

theorem high (k : Fraction α) (d : 0 < T) {f : E → E}
    (h : ContDiffAt ℝ ∞ f z.2) (i : Ix) : Second T α (coords f i) z := by
  have e := ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contDiffAt.comp z
    (h.comp z (f:=Prod.snd) contDiffAt_snd))
  exact Second.c3 k d (e.of_le (by simp))

theorem stationary (f : E → E) (T : ℝ) (z : Y) (i : Ix) : rate T (coords f i) z = 0 := by
  simp [rate,coords]

theorem jac_entry {f : E → E} (h : DifferentiableAt ℝ f z.2) (i j : Ix) :
    ds j (coords f i) z = fderiv ℝ f z.2 (e j) i := by
  have d := (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp _ h.hasFDerivAt
  change fderiv ℝ ((EuclideanSpace.proj i : E →L[ℝ] ℝ) ∘ f) _ _ = _
  rw [d.fderiv]
  rfl

theorem unit_vec (i : Ix) : placed (frame.e i) = e i :=
  (placed.symm_apply_eq.mp (Epoch.step i)).symm

theorem placed_at (x : E) (i : Ix) : frame.l i (placed.symm x) = x i := by
  change BaseMetric.tangent (BaseMetric.tangent.symm (HeatGauge.eu.symm x)) i = _
  rw [BaseMetric.tangent.apply_symm_apply]
  rfl

theorem walk (z : Y) (j : Ix) (t : ℝ) :
    point (height z.2) ((0,lateral z.2) + t • frame.e j) = (slide j t z).2 := by
  simp only [point,Canvas.recenter,add_right_comm (a:=(0,lateral z.2)) (b:=t • frame.e j),
    map_add,map_smul,unit_vec]
  rw [show placed (0,lateral z.2) + placed (height z.2,0) = z.2 by
    rw [← map_add]; exact Canvas.point_center _]
  rfl

end Ricci5.Weld
