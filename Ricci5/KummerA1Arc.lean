import Ricci5.KummerA1ArcMonotone
import Ricci5.KummerA1ScalarImplicit

/-! # The anchored inverse arclength coordinate on a fixed cylinder -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


structure Arc (S T R L : ℝ) (q Z : Scalar) : Prop where
  base : Smooth (cyl S T R) q
  pos : Positive (cyl S T R) q
  small : ∀ z ∈ cyl S T L, |Z z| < R
  eqn : ∀ z ∈ cyl S T L, prim q (pin z.1 (Z z)) = sp 0 z

theorem arc_exists (f : Smooth (cyl S T R) q) (p : Positive (cyl S T R) q) (v : 0 < R) :
    ∃ L, 0 < L ∧ ∃ Z, Arc S T R L q Z := by
  classical
  obtain ⟨b,c,k⟩ := p
  let L := R/2*b
  have g : ∀ z, ∃ d : ℝ, z ∈ cyl S T L → |d| < R ∧ prim q (pin z.1 d) = sp 0 z := by
    intro z
    by_cases j : z ∈ cyl S T L
    · obtain ⟨d,h⟩ := arc_solve f v k j
      exact ⟨d,fun _ => h⟩
    exact ⟨0,fun e => (j e).elim⟩
  choose Z hZ using g
  exact ⟨L,by unfold L; positivity,Z,f,⟨b,c,k⟩,fun _ j => (hZ _ j).1,fun _ j => (hZ _ j).2⟩

theorem Arc.maps (g : Arc S T R L q Z) : MapsTo (lift (axMap Z)) (cyl S T L) (cyl S T R) :=
  fun _ j => pin_in j.1 (g.small _ j)

theorem Arc.restrict (g : Arc S T R L q Z) (d : b ≤ L) : Arc S T R b q Z :=
  ⟨g.base,g.pos,fun _ x => g.small _ (smaller le_rfl d x),
    fun _ x => g.eqn _ (smaller le_rfl d x)⟩

theorem Arc.axial (g : Arc S T R L q Z) : Axial (cyl S T L) Z := by
  intro z j
  apply arc_unique g.base g.pos j.1 (g.small _ j) (g.small _ (axis_in j))
  exact (g.eqn z j).trans ((g.eqn _ (axis_in j)).trans (sp_axis z)).symm

theorem Arc.anchor (g : Arc S T R L q Z) (j : z ∈ cyl S T L) (h : sp 0 z = 0) :
    Z z = 0 := by
  apply arc_unique g.base g.pos j.1 (g.small _ j)
    (by simpa using positive_radius (g.maps j))
  rw [g.eqn z j,h,prim_base]

theorem Arc.smooth (g : Arc S T R L q Z) : Smooth (cyl S T L) Z := by
  intro z j
  let G : Y × ℝ → ℝ := fun y => prim q (pin y.1.1 y.2) - sp 0 y.1
  have h : pin z.1 (Z z) ∈ cyl S T R := g.maps j
  apply scalar_branch (g:=G) j isOpen_Ioo (abs_lt.mp (g.small _ j))
    (sub_eq_zero.mpr (g.eqn _ j))
  · have k : ContDiff ℝ ∞ (fun y : Y × ℝ => pin y.1.1 y.2) :=
      contDiff_fst.fst.prodMk (contDiff_snd.smul (contDiff_const (c:=e 0)))
    exact ((g.base.prim _ h).comp (z,Z z) k.contDiffAt).sub
      ((sp_smooth _).comp contDiff_fst).contDiffAt
  · exact (g.base.prim.pinDeriv h).sub_const (sp 0 z)
  · rw [g.base.prim_x h,Function.comp_apply,pin_axis]
    exact (g.pos.pos h).ne'
  intro y e r u v
  exact arc_unique g.base g.pos e.1 (g.small _ e) (abs_lt.mpr u)
    ((g.eqn _ e).trans (sub_eq_zero.mp v).symm)

end Ricci5.Kummer.AxisChart
