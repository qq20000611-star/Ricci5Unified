import Ricci5.KummerCapWriteHeat
import Ricci5.KummerAxialFamilyAperture

/-! # One choice of smallness suffices for every truncated strip and every allowed period -/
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

open AxialFamily Kummer.Main

theorem ready (g : Setup) :
    ∀ᶠ l in 𝓝[>] 0, ∀ T, Cut g.slab T → ∀ H ∈ g.ball l,
      Ready AxialFamily.patch T g.p.α (family g T l H) := by
  filter_upwards [self_mem_nhdsWithin,
    small_family g (δ:=1/144) (by norm_num),opening_fits g] with l a e b T d H u
  have j := AxialFamily.admissible d a u
  refine ⟨⟨j,fun t x => (e T d H u t x).le⟩,?_⟩
  intro t x
  have m := j.band t x
  rw [←m.sq]
  have y := e T d H u t x
  nlinarith [b T d H u t x,m.scale_pos]

theorem compact_solution (g : Setup) :
    ∀ᶠ l in 𝓝[>] 0, ∀ T, Cut g.slab T → ∀ H ∈ g.ball l,
      ∀ F, Forcing T g.p.α F → ProductAtlas.Symmetric F →
      ∃ U : Tensor, ProductAtlas.Symmetric U ∧ (∀ x, U (0,x) = 0) ∧ RegularField T g.p.α U ∧
        Evolves T (BaseMetric.reference fits (family g T l H))
          (F + reaction fits (family g T l H) T U) U := by
  filter_upwards [ready g] with l h T d H u
  exact heat fits (h T d H u) g.p.holder d.pos

end Ricci5.CapWrite
