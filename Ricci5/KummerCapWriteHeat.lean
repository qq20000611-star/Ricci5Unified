import Ricci5.KummerCapWriteFeedback

/-! # Solving the actual three-mode feedback equation on compact time strips -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open Kummer.Forms Kummer.AxisHeat
variable {U V : Tip → Spin}

open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack value_stack)
open Collar (Fits)
variable {M : Form C2} {x y : E} {T α t : ℝ} {z : Y} {P Q : FiveManifold}
  {A B : Site} {c : J}

open ProductAtlas.Site
open BaseMetric (Good exists_good split_jac lateral_at Path period domain)
variable {f : BaseMetric.Path} {H K : Tip → BaseMetric.Path} {W : Tensor}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {D : ι → Tensor} {R : ι → Tip → BaseMetric.Path}

theorem solve (s : Fits S) (h : Ready S T α f) (k : Fraction α) (p : 0 < T)
    (l : Admissible T α W) (m : ProductAtlas.Symmetric W)
    (F : Tensor) (d : Forcing T α F) (j : ProductAtlas.Symmetric F) :
    ∃ U : Tensor, ProductAtlas.Symmetric U ∧ (∀ x, U (0,x) = 0) ∧ RegularField T α U ∧
      Evolves T W (F + reaction s f T U) U := by
  have b := feedback s h k p l
  have o := equivariance l k m (respects s h)
  obtain ⟨V,u⟩ := Equation.solve b.toFeedback k p (l.atlas.coherent l.compatible)
    (l.atlas.forcing ((source_iff l).mpr d))
  obtain ⟨U,e,w⟩ := o.average b p u j
  exact ⟨U,e,(equation_iff l k).mp w⟩

theorem heat (s : Fits S) (h : Ready S T α f) (k : Fraction α) (p : 0 < T)
    (F : Tensor) (d : Forcing T α F) (j : ProductAtlas.Symmetric F) :
    ∃ U : Tensor, ProductAtlas.Symmetric U ∧ (∀ x, U (0,x) = 0) ∧ RegularField T α U ∧
      Evolves T (BaseMetric.reference s f) (F + reaction s f T U) U :=
  solve s h k p (BaseMetric.parabolic s h.toAdmissiblePeriod k p)
    (BaseMetric.symmetric s h.toAdmissiblePeriod) F d j

end Ricci5.CapWrite
