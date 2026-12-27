import Ricci5.KummerCapLensScope

/-! # The exact metric on the entire inner bundle including the exceptional curve -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open Reading Panel AxialFamily
open Lens (zoom inspectAll)
open Outside (duration duration_pos)
open Metric
variable {L : Main.Setup} {i : Stage L} {c u v w : ℝ}

open BaseMetric (stack value_stack)
open CapScale (dilate dilate_radius)
open ALE (Spin)
variable {o : Spin} {R S : ℝ}

theorem raw (f : Collar.Fits S) (h : Mark.Band o) (j : radiusSq (lateral x) ≤ S)
    (m : radiusSq (lateral x) < 64 * Mark.scale o) (t : ℝ) (b : Tip) (d : Bool) :
    live (slice b d (Frozen.model f o)) (t,x) = stack (Mark.affine o (lateral x)) := by
  have k := CapRead.inside f (show radiusSq (lateral x) ≤ 2*S by linarith [f.pos])
  obtain ⟨a,e⟩ := arc_at (height x)
  have n := at_site k e b d
  have g : x ∈ BaseMetric.domain S (site b d a) := ⟨n,(site b d a).chart.map_target n,mem_univ _⟩
  rw [agree k e]
  change Frozen.table f _ (o,x) = _
  rw [Frozen.active f h g]
  exact congrArg stack (Collar.near_bolt h f.pos j m d).1

omit [FlatShape] in
theorem tangent (e : 0 < r) (x : E) :
    lateral (frame r x) = r⁻¹ • dilate r (lateral x) ∧ height (frame r x) = height x := by
  have g : frame r x = flat ((r⁻¹ • (lateral x).1,r • (lateral x).2),height x) := rfl
  rw [g]
  simp only [lateral,height,flat.symm_apply_apply,dilate,Prod.smul_mk,smul_smul]
  rw [show r⁻¹*r^2=r by field_simp]
  exact ⟨rfl,trivial⟩

theorem pull_affine (e : 0 < r) (h : Mark.Band o) (p : C2) :
    assign (frame r) (stack (Mark.affine (r^2 • o) (dilate r p))) =
      stack (Mark.affine o p) := by
  have m (x y : E) :
      value (assign (frame r) (stack (Mark.affine (r^2 • o) (dilate r p)))) x y =
        value (stack (Mark.affine o p)) x y := by
    rw [assign_value,value_stack (Mark.affine_symm _ _),value_stack (Mark.affine_symm _ _),
      (tangent e x).1,(tangent e x).2,(tangent e y).1,(tangent e y).2,
      map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
      h.dilate_affine e]
    field_simp
  funext j
  simpa only [value_e,key_of] using m (AxisHeat.e j.val.1) (AxisHeat.e j.val.2)

end Ricci5.CapLens
