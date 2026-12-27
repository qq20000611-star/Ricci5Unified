import Ricci5.KummerTestZoneEquivariant

/-! # From an actual local heat equation to exact orthogonality on every cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TestZone

open EguchiHanson EguchiHanson.PeriodForm MeasureTheory
open EguchiHanson.AngularForms.FrameJet
open Kummer
open Kummer.PeriodFrame (magnitude)
open ALE (Spin rad)
open Recenter VolumeRead
variable {v : Spin} {Q H : Slice} {x : Space4} {m : ℝ}

open Kummer.AxisHeat ProductAtlas
open CapRead (record strip)
open Kummer.Residual (Frame)
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I} [FlatShape]
  {U W F : Tensor} {T α S t r : ℝ} {b : Tip} {P₀ : BaseMetric.Path}

open CapWrite (Ready send reaction)
open BoltFrame (material)
open Collar (Fits)
open AtlasHeat Parametrix SliceHeat
variable {H₀ : Tip → BaseMetric.Path} {y : Circle} {D : Tensor}

def restrict (S : ℝ) (b : Tip) (F : Tensor) (t r : ℝ) :=
  material (CapRead.field S b F t r)

theorem sub (S : ℝ) (b : Tip) (F D : Tensor) (t r : ℝ) :
    restrict S b (F-D) t r = restrict S b F t r - restrict S b D t r := by
  unfold restrict
  rw [CapRead.sub_field,Transverse.material_sub]

theorem add (S : ℝ) (b : Tip) (F D : Tensor) (t r : ℝ) :
    restrict S b (F+D) t r = restrict S b F t r + restrict S b D t r := by
  rw [←sub_eq_iff_eq_add,←sub,add_sub_cancel_right]

theorem react (s : Fits S) (h : Ready S T α P₀) (b : Tip) (U : Tensor) (t r : ℝ)
    (m : x ∈ chart 0) :
    restrict S b (reaction s P₀ T U) t r x =
      ALE.inject (P₀ t (Circle.exp r)) (-(record P₀ T S U b).side (t,r)) x := by
  rw [CapRead.record_side s]
  exact CapWrite.exact_insertion s (CapWrite.shifts P₀ T S U) b (h.atTime _ _) m

def Effective (frm : Kummer.Residual.Frame Space4 I) (P₀ : BaseMetric.Path) (T S : ℝ)
    (D U : Tensor) : Prop :=
  ∀ b : Tip, ∀ t ∈ Ioo 0 T, ∀ r : ℝ, EqOn
    ((record P₀ T S U b).interior frm (t,r)) (restrict S b D t r) (sees (CapRead.area P₀ t r))

theorem effective_zero (frm : Kummer.Residual.Frame Space4 I) (s : Fits S)
    (h : Ready S T α P₀) (d : CapRead.Regular T S α P₀ U) (z : ∀ x, U (0,x) = 0)
    (q : Orthogonal S T P₀ F) (e : Effective frm P₀ T S (F + reaction s P₀ T U) U) :
    Orthogonal S T P₀ U := by
  refine vanishes frm d z ?_
  intro b t m r
  have a := q t (Ioo_subset_Icc_self m) b (Circle.exp r)
  rw [at_exp s] at a
  refine (pick_eq (h.band _ _).pos ?_).trans a
  intro x k
  rw [Recenter.Family.corrected,Pi.sub_apply,e b t m r k,add,Pi.add_apply,react s h _ _ _ _ k.1]
  change _ + _ - ALE.inject (P₀ t (Circle.exp r)) _ x = _
  rw [add_sub_cancel_right]
  rfl

end Ricci5.TestZone
