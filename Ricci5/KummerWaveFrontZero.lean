import Ricci5.KummerWaveFrontPass

/-! # A canonical member of the open time states -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.WaveFront

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

omit [FlatShape] in
theorem zero (h : 0 ≤ M) (T α : ℝ) (k : 0 < T) {D : Set Y} (m : D ⊆ slab T) :
    Glass.Estimate D T α M 0 := by
  have z (w : Word) (b : degree w ≤ 2) (y : Y) (n : y ∈ D) :
      tower T 0 w y = 0 := by
    have u : Smooth T 0 y := Smooth.const 0
    simpa using Glass.scale u k (m n) b 0
  refine ⟨h,fun _ _ => Smooth.const 0,?_,?_,?_⟩
  · intro w q y n
    rw [z w q y n,abs_zero]
    exact h
  · intro w q x v y n r a _
    rw [z w q.le y n,z w q.le x v,sub_self,abs_zero]
    positivity
  intro w q x v y n r a _ _
  rw [z w (by omega) y n,z w (by omega) x v,sub_self,abs_zero]
  positivity

theorem nonempty (L : Setup) (c l : ℝ) (h : 0 ≤ M) : (states L c l M).Nonempty := by
  refine ⟨0,Reservoir.member (Eventually.of_forall fun T => ?_)⟩
  refine ⟨fun _ _ => rfl,fun g => map_zero _,fun a _ _ r j => ?_⟩
  rw [map_zero,Pi.zero_apply]
  exact zero h _ _ one_pos Convey.window.sub

end Ricci5.WaveFront
