import Ricci5.KummerMeridianRead
import Ricci5.KummerSafetySmall

/-! # The unperturbed section belongs to every nonempty correction ball -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Offset

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration)
open Panel (Stage)
open Pencil (Stroke)
open MomentFlow (axis raw)
open Kummer.Terminal (Slot)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t r u c M l : ℝ} {s : Slot} {L : Setup}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
variable [FlatShape] {U V : Tensor} {B : ℝ} {P : FiveManifold} {A : Site}
    {a : Stage L} {j : Cascade.Universe L c l M} {b : Tip} {o : ℝ} {q : C2}
open Cascade (Universe phase state ball)
open Kummer.Residual (Form Space Jet up)
open EguchiHanson (Space4 Mat4)
open Rhythm (line source residual Safe)

omit [FlatShape] in
theorem empty (k : 0 ≤ M) (α : ℝ) : Glass.Estimate Convey.Zone 1 α M 0 := by
  have w (z : Y) : Smooth 1 0 z := ⟨contDiffAt_const,differentiableWithinAt_const _⟩
  have d (r : Word) (e : degree r ≤ 2) (z : Y) (h : z ∈ Convey.Zone) :
      tower 1 0 r z = 0 := by
    simpa using Glass.scale (w z) one_pos h.1 e 0
  refine ⟨k,fun z _ => w z,?_,?_,?_⟩
  · intro r e z h
    rwa [d r e z h,abs_zero]
  · intro r e z h y n l f g
    rw [d r e.le z h,d r e.le y n,sub_zero,abs_zero]
    exact mul_nonneg k (Real.rpow_nonneg (by positivity) _)
  intro r e z h y n l f g v
  rw [d r (by omega) z h,d r (by omega) y n,sub_zero,abs_zero]
  exact mul_nonneg k (Real.rpow_nonneg (by positivity) _)

theorem zero (L : Setup) (c l : ℝ) (k : 0 ≤ M) : (0 : Tensor) ∈ Pond.states L c l M := by
  apply Reservoir.member
  apply Eventually.of_forall
  intro T
  refine ⟨fun _ _ => rfl,fun g => map_zero (act g),?_⟩
  intro a _ _ r j
  change Glass.Estimate _ _ _ _ (Pond.read c r j 0)
  rw [map_zero]
  exact empty k _

end Ricci5.Offset
